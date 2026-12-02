import Q3OrbitShape
import H4Core
import OMAStatements.S_oeis_a347637

namespace Q3Orbit
open OMA.S_oeis_a347637
def blocks : Fin 15 → Fin 4 → Fin 4 := ![![0,0,0,3],![0,0,0,3],![0,0,0,3],![0,0,1,2],![0,0,1,2],![0,0,1,2],![0,0,0,3],![0,0,1,2],![0,0,1,2],![0,0,1,2],![0,1,1,1],![0,1,1,1],![0,0,1,2],![0,1,1,1],![0,1,1,1]]
def deficits : Fin 15 → Fin 4 → Fin 3 := ![![0,0,0,2],![0,0,1,1],![0,0,2,0],![0,0,0,2],![0,0,1,1],![0,0,2,0],![0,1,1,0],![0,1,0,1],![0,1,1,0],![0,2,0,0],![0,0,0,2],![0,0,1,1],![1,1,0,0],![1,0,0,1],![2,0,0,0]]
def indexPerm : Fin 24 → Fin 4 → Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]

lemma perm_bij : ∀ i : Fin 24, Function.Bijective (indexPerm i) := by decide +kernel

noncomputable def relabel (i : Fin 24) : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (perm_bij i)

def boundary (o : Fin 15) (k : ℕ) : Position := fun i =>
  (blocks o i : ℕ)*(k+1) + (k - (deficits o i : ℕ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma finite_cover : ∀ a b c d : Fin 4, ∀ r s t u : Fin 3,
    a.val+b.val+c.val+d.val=3 → r.val+s.val+t.val+u.val=2 →
    ∃ o : Fin 15, ∃ e : Fin 24, ∀ i : Fin 4,
      (![a,b,c,d] : Fin 4 → Fin 4) i = blocks o (indexPerm e i) ∧
      (![r,s,t,u] : Fin 4 → Fin 3) i = deficits o (indexPerm e i) := by
  intro a b; fin_cases a <;> fin_cases b <;> decide +kernel

/-- At 7k+1 exactly three quotient tokens leave only two missing units among
four residuals. This provides the complete set of 15 boundary orbits. -/
theorem cover (k : ℕ) (hk : 9≤k) (p : Position) (total : (∑ i,p i)=7*k+1)
    (tokens : (∑ i,p i/(k+1))=3) :
    ∃ o : Fin 15, PebbleH4.Reordered p (boundary o k) := by
  let q (i:Fin 4) := p i/(k+1)
  let r (i:Fin 4) := p i%(k+1)
  let d (i:Fin 4) := k-r i
  have sq : (∑ i,q i)=3 := tokens
  have q3 (i): q i≤3 := by
    have := Finset.single_le_sum (fun (j:Fin 4) _ => Nat.zero_le (q j)) (Finset.mem_univ i)
    omega
  have rk (i): r i≤k := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have dec (i): p i=q i*(k+1)+r i := by
    dsimp [q,r]; rw [Nat.mul_comm (p i/(k+1)),Nat.div_add_mod]
  have dsum : (∑ i,d i)=2 := by
    have ss : (∑ i, (q i*(k+1)+r i)) = 7*k+1 := by simpa only [←dec] using total
    rw [Finset.sum_add_distrib,←Finset.sum_mul,sq] at ss
    simp [Fin.sum_univ_four] at ss ⊢
    have r0:=rk 0; have r1:=rk 1; have r2:=rk 2; have r3:=rk 3
    dsimp [d]
    omega
  have d2 (i) : d i≤2 := by
    have := Finset.single_le_sum (fun (j:Fin 4) _ => Nat.zero_le (d j)) (Finset.mem_univ i)
    omega
  let F (i:Fin 4) : Fin 4 := ⟨q i,by have := q3 i; omega⟩
  let G (i:Fin 4) : Fin 3 := ⟨d i,by have := d2 i; omega⟩
  obtain ⟨o,e,ok⟩ := finite_cover (F 0) (F 1) (F 2) (F 3) (G 0) (G 1) (G 2) (G 3)
    (by simpa only [F,Fin.sum_univ_four] using sq) (by simpa only [G,Fin.sum_univ_four] using dsum)
  refine ⟨o,relabel e,?_⟩
  funext i
  have f : (![F 0,F 1,F 2,F 3] : Fin 4 → Fin 4) i = F i := by fin_cases i <;> rfl
  have g : (![G 0,G 1,G 2,G 3] : Fin 4 → Fin 3) i = G i := by fin_cases i <;> rfl
  obtain ⟨hq,hd⟩ := ok i
  rw [f] at hq; rw [g] at hd
  have qq := congrArg Fin.val hq; have dd := congrArg Fin.val hd
  change q i=(blocks o (indexPerm e i)).val at qq
  change d i=(deficits o (indexPerm e i)).val at dd
  change p i=(blocks o (indexPerm e i)).val*(k+1)+(k-(deficits o (indexPerm e i)).val)
  rw [←qq,←dd,dec]
  have rr:=rk i
  dsimp [d]; omega

lemma boundary_eq (o : Fin 15) (k : ℕ) : boundary o k = PebbleThreeCert.boundary o k := by
  funext i; fin_cases o <;> fin_cases i <;> simp [boundary,blocks,deficits,PebbleThreeCert.boundary]

theorem cover_boundary (k : ℕ) (hk : 9≤k) (p : Position) (total : (∑ i,p i)=7*k+1)
    (tokens : (∑ i,p i/(k+1))=3) : ∃ o : Fin 15, PebbleH4.Reordered p (PebbleThreeCert.boundary o k) := by
  simpa only [boundary_eq] using cover k hk p total tokens

end Q3Orbit
