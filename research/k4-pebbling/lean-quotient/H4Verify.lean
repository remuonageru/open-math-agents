import H4Affine

namespace PebbleH4

abbrev Ix := Fin 12

def src : Ix → Fin 4 := ![0,0,0,1,1,1,2,2,2,3,3,3]
def dst : Ix → Fin 4 := ![1,2,3,0,2,3,0,1,3,0,1,2]
lemma src_ne_dst : ∀ m : Ix, src m ≠ dst m := by decide +kernel
lemma has_index (i j : Fin 4) (ne : i≠j) : ∃ m : Ix, src m=i ∧ dst m=j := by
  revert i j; decide +kernel

def offset {R : Type*} [AddCommGroup R] (k s : R) (m : Ix) (w : Fin 4) : R :=
  if w=src m then -(k+s) else if w=dst m then k else 0

def adv {R : Type*} [AddCommGroup R] (k s : R) (z : Board R) (m : Ix) : Board R := fun w => z w+offset k s m w

def rev {R : Type*} [AddCommGroup R] (k s : R) (z : Board R) (m : Ix) : Board R := fun w => z w-offset k s m w

def start {R : Type*} [AddCommGroup R] (q : Fin 15) (m n : Ix) (k t s : R) : Board R :=
  rev k s (rev k s (shape q k t s) n) m

def mass {R : Type*} [AddCommGroup R] (z : Board R) : R := z 0+z 1+z 2+z 3

def badDom (q : Fin 15) (k t : Aff) (z : Board Aff) : Bool :=
  alwaysGT (-guard q k t one) || (List.finRange 4).any (fun i => alwaysGT (-z i)) ||
  alwaysGT (7 • k+3 • one-mass z)

def goodMove (k : Aff) (z : Board Aff) (m : Ix) : Bool :=
  let y := adv k one z m
  alwaysGE (z (src m) - k - one) && (List.finRange 12).all fun r =>
    alwaysGT (k + one - y (src r)) || noAllowed k (adv k one y r)

def checkLeaf (q : Fin 15) (m n : Ix) (k t : Aff) (code : ℕ) : Bool :=
  let z := start q m n k t one
  if h : code < 12 then goodMove k z ⟨code,h⟩
  else if code = 12 then badDom q k t z else yesAllowed k z

/-- All the integers in a cone satisfying the source assumptions are covered. -/
def Case (q : Fin 15) (m n : Ix) (k t : ℤ) : Prop :=
  let z := start q m n k t 1
  0 ≤ guard q k t 1 → (∀ i, 0 ≤ z i) → 7*k+3 ≤ mass z → Allowed k z ∨ ZSafe k z

lemma shape_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (q : Fin 15) (k t s : R) :
    f ∘ shape q k t s = shape q (f k) (f t) (f s) := by
  funext i; fin_cases q <;> fin_cases i <;> simp [shape]
lemma guard_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (q : Fin 15) (k t s : R) :
    f (guard q k t s) = guard q (f k) (f t) (f s) := by
  fin_cases q <;> simp [guard]
lemma offset_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (k t : R) (m : Ix) (w : Fin 4) :
    f (offset k t m w) = offset (f k) (f t) m w := by
  unfold offset; split_ifs <;> simp
lemma adv_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (k s : R) (z : Board R) (m : Ix) :
    f ∘ adv k s z m = adv (f k) (f s) (f ∘ z) m := by
  funext w; simp [Function.comp_def,adv,offset_map]
lemma rev_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (k s : R) (z : Board R) (m : Ix) :
    f ∘ rev k s z m = rev (f k) (f s) (f ∘ z) m := by
  funext w; simp [Function.comp_def,rev,offset_map]
lemma mass_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (z : Board R) :
    f (mass z) = mass (f ∘ z) := by simp [mass]
lemma start_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (q : Fin 15) (m n : Ix) (k t s : R) :
    f ∘ start q m n k t s = start q m n (f k) (f t) (f s) := by
  simp only [start,rev_map,shape_map]

lemma goodMove_sound (k : Aff) (z : Board Aff) (m : Ix) (h : goodMove k z m = true) (x y : ℕ) :
    ZSafe (ev x y k) (ev x y ∘ z) := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have enough := alwaysGE_sound h1 x y
  simp only [map_sub,ev_one] at enough
  refine ⟨src m,dst m,src_ne_dst m,by dsimp; omega,?_⟩
  intro i j ij legal
  obtain ⟨r,rfl,rfl⟩ := has_index i j ij
  have bad := List.all_eq_true.mp h2 r (List.mem_finRange _)
  rcases Bool.or_eq_true_iff.mp bad with noleg|yes
  · have h' := alwaysGT_sound noleg x y
    have em := congrFun (adv_map (ev x y) k one z m) (src r)
    simp only [Function.comp_apply,ev_one] at em
    simp only [map_sub,map_add,ev_one,em] at h'
    change ev x y k + 1 ≤ adv (ev x y k) 1 (ev x y ∘ z) m (src r) at legal
    omega
  · have h' := noAllowed_sound _ _ yes x y
    simp only [adv_map,ev_one] at h'
    exact h'

lemma leaf_sound (q : Fin 15) (m n : Ix) (k t : Aff) (code : ℕ) (h : checkLeaf q m n k t code = true) (x y : ℕ) :
    Case q m n (ev x y k) (ev x y t) := by
  let z := start q m n k t one
  have he : ev x y ∘ z = start q m n (ev x y k) (ev x y t) 1 := by simp only [z,start_map,ev_one]
  change 0 ≤ guard q (ev x y k) (ev x y t) 1 → _
  intro hg nonneg high
  change Allowed _ _ ∨ ZSafe _ _
  rw [←he] at nonneg high ⊢
  unfold checkLeaf at h
  dsimp only at h
  split at h
  · exact Or.inr (goodMove_sound k z _ h x y)
  split at h
  · change badDom q k t z = true at h
    simp only [badDom,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · have v := alwaysGT_sound h x y
      simp only [map_neg,guard_map,ev_one] at v; omega
    · obtain ⟨i,hi,hn⟩ := List.any_eq_true.mp h
      have v := alwaysGT_sound hn x y
      have g := nonneg i
      simp only [map_neg] at v
      simp only [Function.comp_apply] at g
      omega
    · have v := alwaysGT_sound h x y
      change 0 < ev x y (7 • k+3 • one - mass z) at v
      rw [map_sub,map_add,map_nsmul,map_nsmul,mass_map,ev_one] at v
      norm_num [nsmul_eq_mul] at v
      omega
  · exact Or.inl (yesAllowed_sound k z h x y)

/-- A certificate splits the nonnegative integer quadrant using a coordinate
zero test or by comparing the coordinates. A leaf gives a fixed move, an
impossible source, or a source already in the allowed family. -/
inductive Tree where
  | leaf (code : ℕ)
  | split (axis : Fin 3) (left right : Tree)

def twist (code : Fin 6) (f : Aff) : Aff :=
  let (c,a,b) := f
  match code.val with
  | 0 => (c,0,b)
  | 1 => (c+a,a,b)
  | 2 => (c,a,0)
  | 3 => (c+b,a,b)
  | 4 => (c,a+b,b)
  | _ => (c+a,a,a+b)

def leftCode (a : Fin 3) : Fin 6 := ⟨2*a.val,by omega⟩
def rightCode (a : Fin 3) : Fin 6 := ⟨2*a.val+1,by omega⟩

def checkTree (q : Fin 15) (m n : Ix) (k t : Aff) : Tree → Bool
  | .leaf l => checkLeaf q m n k t l
  | .split a l r => checkTree q m n (twist (leftCode a) k) (twist (leftCode a) t) l &&
      checkTree q m n (twist (rightCode a) k) (twist (rightCode a) t) r

lemma covers_split (a : Fin 3) (x y : ℕ) :
  ∃ (b : Fin 6) (x' y' : ℕ), (b = leftCode a ∨ b = rightCode a) ∧ ∀ f : Aff, ev x' y' (twist b f) = ev x y f := by
  fin_cases a
  · cases x with
    | zero => exact ⟨0,0,y,Or.inl rfl,by rintro ⟨c,u,v⟩; simp [ev,twist]⟩
    | succ x => exact ⟨1,x,y,Or.inr rfl,by rintro ⟨c,u,v⟩; simp [ev,twist]; ring⟩
  · cases y with
    | zero => exact ⟨2,x,0,Or.inl rfl,by rintro ⟨c,u,v⟩; simp [ev,twist]⟩
    | succ y => exact ⟨3,x,y,Or.inr rfl,by rintro ⟨c,u,v⟩; simp [ev,twist]; ring⟩
  · by_cases h : x ≤ y
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨4,x,d,Or.inl rfl,by rintro ⟨c,u,v⟩; simp [ev,twist]; ring⟩
    · have hh : y+1≤x := by omega
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
      exact ⟨5,d,y,Or.inr rfl,by rintro ⟨c,u,v⟩; simp [ev,twist]; ring⟩

lemma tree_sound (q : Fin 15) (m n : Ix) (k t : Aff) (tree : Tree) (h : checkTree q m n k t tree=true) (x y : ℕ) :
    Case q m n (ev x y k) (ev x y t) := by
  induction tree generalizing k t x y with
  | leaf l => exact leaf_sound _ _ _ _ _ _ h x y
  | split a l r ihl ihr =>
    obtain ⟨b,u,v,o,e⟩ := covers_split a x y
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rw [←e k,←e t]
    rcases o with rfl|rfl
    · exact ihl _ _ hl _ _
    · exact ihr _ _ hr _ _

end PebbleH4
