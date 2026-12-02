import Gaps
namespace QRTrees
open PebbleQuotient OMA.S_oeis_a347637

/-- Quotient-neutral representative with a zero/positive first residual and
each successive gap clipped at two. -/
def repState (q : Fin 4 → ℕ) (z : Fin 2) (u v w : Fin 3) : State :=
  ⟨q, ![z.val, z.val+u.val, z.val+u.val+v.val, z.val+u.val+v.val+w.val]⟩

def tag (a b : ℕ) : Fin 3 := ⟨min (b-a) 2,by omega⟩
def zeroTag (a : ℕ) : Fin 2 := ⟨min a 1,by omega⟩

def compressed (s : State) := repState s.q (zeroTag (s.r 0))
  (tag (s.r 0) (s.r 1)) (tag (s.r 1) (s.r 2)) (tag (s.r 2) (s.r 3))

theorem gap_tag {a b : ℕ} (h : a ≤ b) (x : ℕ) : Gap a b x (x+(tag a b).val) := by
  simp only [Gap,tag]
  omega

theorem sameGaps_compressed (s : State) (order : Monotone s.r) : SameGaps s (compressed s) := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · change s.r 0=0 ↔ min (s.r 0) 1=0
    omega
  · exact gap_tag (order (show (0:Fin 4)≤1 by decide)) _
  · exact gap_tag (order (show (1:Fin 4)≤2 by decide)) _
  · exact gap_tag (order (show (2:Fin 4)≤3 by decide)) _

theorem cap_repState (q : Fin 4 → ℕ) (z : Fin 2) (u v w : Fin 3) (i : Fin 4) :
    (repState q z u v w).r i < 16 := by
  have h0:=z.isLt; have h1:=u.isLt; have h2:=v.isLt;have h3:=w.isLt
  fin_cases i <;> simp [repState] <;> omega

theorem cap_compressed (s : State) (i : Fin 4) : (compressed s).r i < 16 := cap_repState _ _ _ _ _ _

theorem canonical_compressed {s : State} (he : canonical s (Equiv.refl _)) :
    canonical (compressed s) (Equiv.refl _) := by
  have g := sameGaps_compressed s (fun _ _ h => canon_residue he h)
  intro i j hij
  have old := Prod.Lex.toLex_le_toLex.mp (he hij)
  apply Prod.Lex.toLex_le_toLex.mpr
  change (compressed s).r i < (compressed s).r j ∨
    (compressed s).r i = (compressed s).r j ∧ s.q i ≤ s.q j
  change s.r i < s.r j ∨ s.r i = s.r j ∧ s.q i ≤ s.q j at old
  rcases g.pair i j hij with a|a|a <;> omega

/-- The weak compositions of three into four parts in lexicographic order. -/
def rowQuot (row : Fin 20) : Fin 4 → ℕ :=
  ![![0,0,0,3], ![0,0,1,2], ![0,0,2,1], ![0,0,3,0], ![0,1,0,2], ![0,1,1,1], ![0,1,2,0], ![0,2,0,1], ![0,2,1,0], ![0,3,0,0], ![1,0,0,2], ![1,0,1,1], ![1,0,2,0], ![1,1,0,1], ![1,1,1,0], ![1,2,0,0], ![2,0,0,1], ![2,0,1,0], ![2,1,0,0], ![3,0,0,0]] row

theorem row_complete : ∀ a b c d : Fin 4, a.val+b.val+c.val+d.val=3 →
    ∃ row : Fin 20, rowQuot row = ![a.val,b.val,c.val,d.val] := by decide

theorem row_of_rank {s : State} (hr : s.rank=3) : ∃ row : Fin 20, s.q=rowQuot row := by
  change ∑ i,s.q i=3 at hr
  rw [Fin.sum_univ_four] at hr
  obtain ⟨row,eq⟩ := row_complete ⟨s.q 0,by omega⟩ ⟨s.q 1,by omega⟩
    ⟨s.q 2,by omega⟩ ⟨s.q 3,by omega⟩ (by simpa using hr)
  refine ⟨row,?_⟩
  rw [eq]
  funext i
  fin_cases i <;> rfl

/-- Ties in residue order must be in increasing quotient order. -/
def Fits (row : Fin 20) (u v w : Fin 3) : Prop :=
    (u=0 → rowQuot row 0 ≤ rowQuot row 1) ∧ (v=0 → rowQuot row 1 ≤ rowQuot row 2) ∧
    (w=0 → rowQuot row 2 ≤ rowQuot row 3)
instance (row : Fin 20) (u v w : Fin 3) : Decidable (Fits row u v w) :=
  inferInstanceAs (Decidable ((_ → _) ∧ (_ → _) ∧ (_ → _)))

theorem tie_le {s : State} (he : canonical s (Equiv.refl _)) {i j : Fin 4} (ij : i ≤ j)
    (tie : tag (s.r i) (s.r j) = 0) : s.q i ≤ s.q j := by
  have h := Prod.Lex.toLex_le_toLex.mp (he ij)
  change s.r i < s.r j ∨ s.r i = s.r j ∧ s.q i ≤ s.q j at h
  have hz := congrArg Fin.val tie
  change min (s.r j - s.r i) 2=0 at hz
  omega

def repRow (row : Fin 20) (z : Fin 2) (u v w : Fin 3) : State := repState (rowQuot row) z u v w

/-- Exhaustivity of the bounded source cells. The sole residue assumptions on the
arbitrary board passed to each cell are agreement of its three gap classes and
whether its first residual is zero. -/
theorem forall_sorted_three {P : State → Prop}
    (checked : ∀ row z u v w, Fits row u v w →
      ∀ s : State, SameGaps s (repRow row z u v w) → P s)
    (s : State) (hr : s.rank=3) (he : canonical s (Equiv.refl _)) : P s := by
  obtain ⟨row,hq⟩ := row_of_rank hr
  let u := tag (s.r 0) (s.r 1)
  let v := tag (s.r 1) (s.r 2)
  let w := tag (s.r 2) (s.r 3)
  have fits : Fits row u v w := by
    unfold Fits
    rw [← hq]
    exact ⟨tie_le he (by decide : (0:Fin 4)≤1),tie_le he (by decide : (1:Fin 4)≤2),
      tie_le he (by decide : (2:Fin 4)≤3)⟩
  apply checked row (zeroTag (s.r 0)) u v w fits s
  simpa only [compressed,repRow,hq] using sameGaps_compressed s (fun _ _ h => canon_residue he h)

end QRTrees
#print axioms QRTrees.forall_sorted_three
