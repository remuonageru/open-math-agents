import OMAReductions.R_oeis_a347637_R1
import Mathlib

/-!
Two-turn preservation for the sparse exceptions in @whiteblueman's proposed
reduction, using note #881663. The earlier pair strategy and contrast certificate
come from @remuonageru's notes #836465, #836511 and #836521. Credit: @remuonageru.

An unpaired source that is outside the sparse family admits a move that
avoids pairs after any response. If some response reaches a nonpaired allowed
state, the source is a relabeling of one of its 144 two-move inverse images.
For each of the 15 final templates there is at most one free parameter besides
k. The `Tree` certificates cover the entire integer parameter quadrant by a
coordinate-zero split or a comparison of its two coordinates. Every leaf
excludes the source, recognizes the current allowed state, or supplies a legal
move and checks every reply. The definitions and kernel computations below
verify the externally found choices.
-/
namespace PebbleClosure
open OMA.S_oeis_a347637
abbrev Pair (c : Position) : Prop :=
  (c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)

def pos (t : Fin 3) (i : Fin 4) : Bool := decide (i=0 ∨ i.val=t.val+1)
def sgn (x : Bool) : ℤ := if x then 1 else -1
def contrast (c : Position) (t : Fin 3) : ℤ := ∑ i, sgn (pos t i)*(c i : ℤ)
def delta (k : ℤ) (t : Fin 3) (i j : Fin 4) : ℤ :=
  sgn (pos t j)*k - sgn (pos t i)*(k+1)
abbrev zeros (x y z : ℤ) : Prop := (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)

lemma pair_iff (c : Position) : Pair c ↔ zeros (contrast c 0) (contrast c 1) (contrast c 2) := by
  simp [Pair,zeros,contrast,Fin.sum_univ_four,pos,sgn]
  omega

lemma move_contrast (k : ℕ) (c : Position) (i j : Fin 4) (ne : i≠j)
    (h : k+1≤ c i) (t : Fin 3) :
    contrast (move k c i j) t=contrast c t+delta k t i j := by
  have point (v : Fin 4) : sgn (pos t v)*(move k c i j v : ℤ) =
      sgn (pos t v)*(c v : ℤ) - (if v=i then sgn (pos t i)*(k+1 : ℕ) else 0) +
      (if v=j then sgn (pos t j)*(k:ℤ) else 0) := by
    by_cases e : v=i
    · subst v; simp [move,ne,Nat.cast_sub h,mul_sub]
    · by_cases f : v=j
      · subst v; simp [move,e,mul_add]
      · simp [move,e,f]
  simp only [contrast,point,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,delta,Nat.cast_add,Nat.cast_one]
  ring

def pack (k z : ℤ) : Fin 10 :=
  if z=0 then 0 else if z=2 then 1 else if z= -2 then 2 else
  if z=2*k then 3 else if z= -(2*k) then 4 else if z=2*k+2 then 5 else
  if z= -(2*k+2) then 6 else if z=4*k+2 then 7 else if z= -(4*k+2) then 8 else 9

def model (z : Fin 10) : ℤ := ![0,2,-2,6,-6,8,-8,14,-14,123] z

lemma zero_pack (k z : ℤ) : model (pack k z)=0 ↔ z=0 := by
  unfold pack
  split_ifs <;> simp_all [model]

def off (k : ℤ) (a b c d : Bool) : ℤ := (sgn a+sgn c)*(k+1)-(sgn b+sgn d)*k

set_option maxHeartbeats 4000000 in
lemma transfer (k : ℤ) (hk : 3≤k) (a b c d : Bool) :
    model (pack k (off k a b c d))=off 3 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [off,sgn,Bool.false_eq_true,if_false,if_true] <;> unfold pack <;>
    split_ifs <;> first | rfl | omega

def goalOffset (k : ℤ) (i j u v : Fin 4) (r : Fin 3) : ℤ :=
  off k (pos r i) (pos r j) (pos r u) (pos r v)

def twoeq (a b c x y z : ℤ) : Prop := (a=x ∧ b=y) ∨ (a=x ∧ c=z) ∨ (b=y ∧ c=z)
instance (a b c x y z : ℤ) : Decidable (twoeq a b c x y z) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma finite_avoid : ∀ (a b c : Fin 10) (p q : Fin 4), p≠q →
    ¬ zeros (model a) (model b) (model c) →
    ∃ i j : Fin 4, (i=p ∨ i=q) ∧ i≠j ∧ ∀ u v : Fin 4, u≠v →
    ¬twoeq (model a) (model b) (model c) (goalOffset 3 i j u v 0) (goalOffset 3 i j u v 1) (goalOffset 3 i j u v 2) := by
  intro a; fin_cases a <;> decide +kernel


lemma two_donors (k : ℕ) (hk : 3≤k) (c : Position) (hc : ¬Pair c)
    (p q : Fin 4) (pq : p≠q) (hp : k+1≤ c p) (hq : k+1≤ c q) :
    ∃ i j : Fin 4, i≠j ∧ k+1≤ c i ∧ ∀ u v : Fin 4, u≠v →
        k+1≤ move k c i j u → ¬Pair (move k (move k c i j) u v) := by
  let z (r : Fin 3) := pack k (contrast c r)
  have no : ¬zeros (model (z 0)) (model (z 1)) (model (z 2)) := by
    simpa only [z,zeros,zero_pack, pair_iff] using hc
  obtain ⟨i,j,who,ij,against⟩ := finite_avoid _ _ _ p q pq no
  have donor : k+1≤ c i := by rcases who with rfl|rfl <;> assumption
  refine ⟨i,j,ij,donor,?_⟩
  intro u v uv other he
  apply against u v uv
  have get (r : Fin 3) (eq : contrast (move k (move k c i j) u v) r=0) :
      model (z r)=goalOffset 3 i j u v r := by
    rw [move_contrast k _ _ _ uv other,move_contrast k _ _ _ ij donor] at eq
    have re : contrast c r = goalOffset k i j u v r := by
      dsimp [delta] at eq
      dsimp [goalOffset,off]
      linear_combination eq
    rw [show z r=pack k (goalOffset k i j u v r) by rw [←re]]
    exact transfer k (by exact_mod_cast hk) _ _ _ _
  rcases (pair_iff _).mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨get 0 h1,get 1 h2⟩
  · exact Or.inr (Or.inl ⟨get 0 h1,get 2 h2⟩)
  · exact Or.inr (Or.inr ⟨get 1 h1,get 2 h2⟩)

lemma move_bounds (k : ℕ) (c : Position) (i j v : Fin 4) :
    c v≤ move k c i j v+(k+1) ∧ move k c i j v≤ c v+k := by
  by_cases h : v=i
  · subst v; simp [move]; omega
  · by_cases e : v=j
    · subst v; simp [move,h]; omega
    · simp [move,h,e]

lemma has_mate (c : Position) (h : Pair c) (v : Fin 4) : ∃ w,w≠v ∧ c w=c v := by
  classical
  rcases h with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;> fin_cases v <;>
    first | exact ⟨0,by decide,by grind⟩ | exact ⟨1,by decide,by grind⟩ |
      exact ⟨2,by decide,by grind⟩ | exact ⟨3,by decide,by grind⟩

/-- Every unpaired position of total greater than 8k+2 has a legal move
whose every legal response still leaves an unpaired position. -/
theorem structural (k : ℕ) (hk : 3≤k) (c : Position) (total : 8*k+2<∑ i,c i) (hc : ¬Pair c) :
    ∃ i j : Fin 4, i≠j ∧ k+1≤ c i ∧ ∀ u v : Fin 4, u≠v →
        k+1≤ move k c i j u → ¬Pair (move k (move k c i j) u v) := by
  classical
  obtain ⟨p,_,largest⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have maxp (i : Fin 4) : c i≤ c p := largest i (Finset.mem_univ _)
  have hp : k+1≤ c p := by
    rw [Fin.sum_univ_four] at total
    have := maxp 0;have := maxp 1;have := maxp 2;have := maxp 3
    omega
  by_cases two : ∃ q, p≠q ∧ k+1≤ c q
  · obtain ⟨q,pq,hq⟩ := two
    exact two_donors k hk c hc p q pq hp hq
  · have others (i : Fin 4) (h : i≠p) : c i≤k := by
      by_contra! bad
      exact two ⟨i,h.symm,bad⟩
    have sum : (∑ i∈Finset.univ.erase p,c i) ≤ 3*k := by
      calc
        _ ≤ ∑ _i ∈ Finset.univ.erase p,k := Finset.sum_le_sum fun i hi => others i (Finset.mem_erase.mp hi).1
        _ = 3*k := by simp
    have eq := Finset.sum_erase_add Finset.univ c (Finset.mem_univ p)
    have big : 5*k+2<c p := by omega
    obtain ⟨j,ne⟩ := exists_ne p
    refine ⟨p,j,ne.symm,hp,?_⟩
    intro u v _ _ pair
    obtain ⟨w,wp,equal⟩ := has_mate _ pair p
    have lowp := (move_bounds k c p j p).1
    have lowp' := (move_bounds k (move k c p j) u v p).1
    have hiw := (move_bounds k c p j w).2
    have hiw' := (move_bounds k (move k c p j) u v w).2
    have := others w wp
    omega

end PebbleClosure

namespace PebbleClosure
open OMA.S_oeis_a347637

/-- A triple with its fourth pile higher by exactly `4*k+2`. -/
def triple (k : ℕ) (c : Position) : Prop :=
  ∃ p : Fin 4, ∃ t ≤ k, c p = t+4*k+2 ∧ ∀ w, w ≠ p → c w = t

/-- From a single donor higher than `4*k+2`, a paired board after two moves
requires both transfers to the same recipient from this donor. -/
lemma same_recipient_of_pair (k : ℕ) (c : Position) (p j : Fin 4)
    (one : ∀ i, i ≠ p → c i ≤ k) (big : 4*k+2 < c p) (pj : p ≠ j)
    (u v : Fin 4) (uv : u ≠ v)
    (pair : Pair (move k (move k c p j) u v)) : c p = c j+4*k+2 := by
  obtain ⟨w,wp,eq⟩ := has_mate _ pair p
  have hw := one w wp
  have pp : move k c p j p = c p-(k+1) := by simp [move]
  by_cases up : u = p
  · subst u
    have pp' : move k (move k c p j) p v p = c p - (k+1) - (k+1) := by simp [move]
    rw [pp'] at eq
    by_cases wj : w=j
    · by_cases wv : w=v
      · simp only [move,if_neg wp,if_pos wj,if_pos wv] at eq
        rw [←wj]; omega
      · simp only [move,if_neg wp,if_pos wj,if_neg wv] at eq
        omega
    · by_cases wv : w=v
      · simp only [move,if_neg wp,if_neg wj,if_pos wv] at eq
        omega
      · simp only [move,if_neg wp,if_neg wj,if_neg wv] at eq
        omega
  · have bound := (move_bounds k (move k c p j) u v w).2
    have bound' := (move_bounds k c p j w).2
    have donor : c p-(k+1) ≤ move k (move k c p j) u v p := by
      unfold move
      rw [if_neg (Ne.symm up),if_pos rfl]
      split <;> omega
    omega

/-- Above `7*k+2`, the equal-low triple family is the only additional
obstruction to the two-move pair-avoidance strategy. -/
theorem structural_seven (k : ℕ) (hk : 3 ≤ k) (c : Position)
    (total : 7*k+3 ≤ ∑ i,c i) (hpairs : ¬Pair c) (htriple : ¬triple k c) :
    ∃ i j : Fin 4, i≠j ∧ k+1 ≤ c i ∧ ∀ u v : Fin 4, u≠v →
        k+1 ≤ move k c i j u → ¬Pair (move k (move k c i j) u v) := by
  classical
  obtain ⟨p,_,largest⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have maxp (i : Fin 4) : c i≤ c p := largest i (Finset.mem_univ _)
  have hp : k+1≤ c p := by
    rw [Fin.sum_univ_four] at total
    have := maxp 0; have := maxp 1; have := maxp 2; have := maxp 3
    omega
  by_cases two : ∃ q, p≠q ∧ k+1≤ c q
  · obtain ⟨q,pq,hq⟩ := two
    exact two_donors k hk c hpairs p q pq hp hq
  · have others (i : Fin 4) (h : i≠p) : c i≤k := by
      by_contra! bad
      exact two ⟨i,h.symm,bad⟩
    have sum : (∑ i∈Finset.univ.erase p,c i) ≤ 3*k := by
      calc
        _ ≤ ∑ _i ∈ Finset.univ.erase p,k := Finset.sum_le_sum fun i hi => others i (Finset.mem_erase.mp hi).1
        _ = 3*k := by simp
    have eq := Finset.sum_erase_add Finset.univ c (Finset.mem_univ p)
    have big : 4*k+2 < c p := by omega
    obtain ⟨j,pj,unequal⟩ : ∃ j : Fin 4, j ≠ p ∧ c p ≠ c j+4*k+2 := by
      by_contra! bad
      obtain ⟨j,jp⟩ := exists_ne p
      apply htriple ⟨p,c j,others _ jp,bad j jp,?_⟩
      intro w wp
      have := bad w wp
      have := bad j jp
      omega
    refine ⟨p,j,pj.symm,hp,?_⟩
    intro u v uv _ pair
    exact unequal (same_recipient_of_pair k c p j others big pj.symm u v uv pair)

end PebbleClosure

namespace PebbleH4

abbrev Board (R : Type*) := Fin 4 → R

def zmove (k : ℤ) (z : Board ℤ) (i j : Fin 4) : Board ℤ :=
  fun v => z v + (if v=i then -(k+1) else if v=j then k else 0)

def sortedCases (k a b c d : ℤ) : Prop :=
  (a=b ∧ c=d) ∨
  (a=b ∧ a=c ∧ d=a+4*k+2 ∧ a≤k) ∨
  (a+b+c+d=7*k+1 ∧ (
    (a=0 ∧ b=0 ∧ c=k-2 ∧ d=6*k+3) ∨
    (a=0 ∧ b=0 ∧ c=k ∧ d=6*k+1) ∨
    (a=1 ∧ b=k ∧ c=3*k ∧ d=3*k) ∨
    (a+b=k-1 ∧ c=3*k+1 ∧ d=3*k+1) ∨
    (a=k-1 ∧ b=k ∧ k≤c ∧ c≤k+2) ∨
    (a=k ∧ b=k ∧ k≤c ∧ 2*c≤3*k-1))) ∨
  (a+b+c+d=7*k+3 ∧ ((a=0 ∧ b=0 ∧ c=k-1 ∧ d=6*k+4) ∨ (a=k ∧ b=k ∧ k≤c ∧ c≤k+2))) ∨
  (a+b+c+d=7*k+5 ∧ a=0 ∧ b=0 ∧ c=k ∧ d=6*k+5) ∨
  (a=0 ∧ b=2*k+1 ∧ c=2*k+1 ∧ d=4*k+2)

def Reordered {R : Type*} (z w : Board R) : Prop := ∃ e : Equiv.Perm (Fin 4), z = w ∘ e

def Allowed (k : ℤ) (z : Board ℤ) : Prop :=
  ∃ a b c d : ℤ, a≤b ∧ b≤c ∧ c≤d ∧ Reordered z ![a,b,c,d] ∧ sortedCases k a b c d

def ZSafe (k : ℤ) (z : Board ℤ) : Prop :=
  ∃ i j : Fin 4, i≠j ∧ k+1 ≤ z i ∧ ∀ u v : Fin 4, u≠v →
    k+1 ≤ zmove k z i j u → ¬Allowed k (zmove k (zmove k z i j) u v)

/-- The 15 nonpaired sparse templates of the proposed upper bound. Parameters
`k`, `t` and `one` are available over any additive commutative group. -/
def shape {R : Type*} [AddCommGroup R] (q : Fin 15) (k t one : R) : Board R :=
  match q.val with
  | 0 => ![t,t,t,t+4 • k+2 • one]
  | 1 => ![0,0,k-2 • one,6 • k+3 • one]
  | 2 => ![0,0,k,6 • k+one]
  | 3 => ![one,k,3 • k,3 • k]
  | 4 => ![t,k-one-t,3 • k+one,3 • k+one]
  | 5 => ![k-one,k,k,4 • k+2 • one]
  | 6 => ![k-one,k,k+one,4 • k+one]
  | 7 => ![k-one,k,k+2 • one,4 • k]
  | 8 => ![k,k,k+t,4 • k+one-t]
  | 9 => ![0,0,k-one,6 • k+4 • one]
  | 10 => ![k,k,k,4 • k+3 • one]
  | 11 => ![k,k,k+one,4 • k+2 • one]
  | 12 => ![k,k,k+2 • one,4 • k+one]
  | 13 => ![0,0,k,6 • k+5 • one]
  | _ => ![0,2 • k+one,2 • k+one,4 • k+2 • one]

def guard {R : Type*} [AddCommGroup R] (q : Fin 15) (k t one : R) : R :=
  match q.val with
  | 0 => k-t
  | 4 => k-one-t
  | 8 => k-one-2 • t
  | _ => 0

end PebbleH4

namespace PebbleH4

lemma Reordered.refl {R : Type*} (z : Board R) : Reordered z z := ⟨.refl _,rfl⟩
lemma Reordered.symm {R : Type*} {z w : Board R} (h : Reordered z w) : Reordered w z := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨e.symm,by funext i; simp⟩
lemma Reordered.trans {R : Type*} {z w u : Board R} (h : Reordered z w) (g : Reordered w u) : Reordered z u := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := g
  exact ⟨e.trans f,by rw [he,hf]; rfl⟩

def step (z : Board ℤ) (i j : Fin 4) : Board ℤ :=
  if z i ≤ z j then z else z ∘ Equiv.swap i j

def zsort (z : Board ℤ) : Board ℤ :=
  step (step (step (step (step z 0 1) 2 3) 0 2) 1 3) 1 2

def Sorted (c : Board ℤ) : Prop := c 0≤c 1 ∧ c 1≤c 2 ∧ c 2≤c 3

lemma reordered_step (z : Board ℤ) (i j : Fin 4) : Reordered (step z i j) z := by
  unfold step
  split
  · exact .refl _
  · exact ⟨_,rfl⟩

lemma reordered_sort (z : Board ℤ) : Reordered z (zsort z) := by
  apply Reordered.symm
  unfold zsort
  exact (reordered_step ..).trans ((reordered_step ..).trans ((reordered_step ..).trans ((reordered_step ..).trans (reordered_step ..))))

lemma step_left (z : Board ℤ) (i j : Fin 4) : step z i j i = min (z i) (z j) := by
  unfold step
  split <;> rename_i h
  · simp [min_eq_left h]
  · simp [min_eq_right (le_of_not_ge h)]
lemma step_right (z : Board ℤ) (i j : Fin 4) : step z i j j = max (z i) (z j) := by
  unfold step
  split <;> rename_i h
  · simp [max_eq_right h]
  · simp [max_eq_left (le_of_not_ge h)]
lemma step_ne (z : Board ℤ) (i j v : Fin 4) (hi : v≠i) (hj : v≠j) : step z i j v = z v := by
  unfold step
  split <;> simp [Equiv.swap_apply_of_ne_of_ne hi hj]

lemma sorted_zsort (z : Board ℤ) : Sorted (zsort z) := by
  simp (disch := decide) only [Sorted,zsort,step_left,step_right,step_ne]
  omega

lemma reordered_lists {R : Type*} {z w : Board R} (h : Reordered z w) :
    ([z 0,z 1,z 2,z 3] : List R).Perm [w 0,w 1,w 2,w 3] := by
  obtain ⟨e,rfl⟩ := h
  have he : (List.ofFn fun i => w (e i)).Perm (List.ofFn w) := by
    exact Equiv.Perm.ofFn_comp_perm e w
  simpa [List.ofFn_succ] using he

lemma sorted_unique {s z : Board ℤ} (hs : Sorted s) (hz : Sorted z) (p : Reordered s z) : s=z := by
  have s' : ([s 0,s 1,s 2,s 3] : List ℤ).Pairwise (·≤·) := by
    simp [Sorted] at hs; simp; omega
  have z' : ([z 0,z 1,z 2,z 3] : List ℤ).Pairwise (·≤·) := by
    simp [Sorted] at hz; simp; omega
  have he := (reordered_lists p).eq_of_pairwise' s' z'
  simp only [List.cons.injEq] at he
  funext i; fin_cases i <;> simp_all

lemma allowed_iff_sorted (k : ℤ) (z : Board ℤ) :
    Allowed k z ↔ sortedCases k (zsort z 0) (zsort z 1) (zsort z 2) (zsort z 3) := by
  constructor
  · rintro ⟨a,b,c,d,ab,bc,cd,p,f⟩
    have h : zsort z = ![a,b,c,d] := sorted_unique (sorted_zsort _) (by simpa [Sorted] using And.intro ab (And.intro bc cd)) ((reordered_sort _).symm.trans p)
    simpa [h] using f
  · intro h
    let s := zsort z
    have he : s = ![s 0,s 1,s 2,s 3] := by ext i; fin_cases i <;> rfl
    obtain ⟨ab,bc,cd⟩ := sorted_zsort z
    exact ⟨s 0,s 1,s 2,s 3,ab,bc,cd,he ▸ reordered_sort z,h⟩

end PebbleH4

namespace PebbleH4

/-- The value is `constant + first*x + second*y` for nonnegative `x,y`. -/
abbrev Aff := ℤ × ℤ × ℤ
def one : Aff := (1,0,0)
def kval : Aff := (9,2,0)
def tval : Aff := (0,0,1)

def ev (x y : ℕ) : Aff →+ ℤ where
  toFun f := f.1+f.2.1*x+f.2.2*y
  map_zero' := by simp
  map_add' f g := by simp; ring

@[simp] lemma ev_one (x y : ℕ) : ev x y one = 1 := by simp [ev,one]
@[simp] lemma ev_kval (x y : ℕ) : ev x y kval = 9+2*x := by simp [ev,kval]
@[simp] lemma ev_tval (x y : ℕ) : ev x y tval = y := by simp [ev,tval]

def alwaysGE (f : Aff) : Bool := decide (0≤f.1) && decide (0≤f.2.1) && decide (0≤f.2.2)
def alwaysGT (f : Aff) : Bool := decide (0<f.1) && decide (0≤f.2.1) && decide (0≤f.2.2)

lemma alwaysGE_sound {f : Aff} (h : alwaysGE f = true) (x y : ℕ) : 0 ≤ ev x y f := by
  simp [alwaysGE] at h
  rcases h with ⟨⟨ha,hb⟩,hc⟩
  simp only [ev,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  positivity
lemma alwaysGT_sound {f : Aff} (h : alwaysGT f = true) (x y : ℕ) : 0 < ev x y f := by
  simp [alwaysGT] at h
  rcases h with ⟨⟨ha,hb⟩,hc⟩
  simp only [ev,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  positivity

def cmpAff (z : Board Aff) (i j : Fin 4) : Option (Board Aff) :=
  if alwaysGE (z i-z j) then some (z ∘ Equiv.swap i j)
  else if alwaysGE (z j-z i) then some z
  else none

lemma cmpAff_sound (z z' : Board Aff) (i j : Fin 4) (h : cmpAff z i j = some z') (x y : ℕ) :
    ev x y ∘ z' = step (ev x y ∘ z) i j := by
  unfold cmpAff at h
  split at h
  · rename_i hi
    obtain rfl := Option.some.inj h
    have order := alwaysGE_sound hi x y
    rw [map_sub] at order
    by_cases eq : ev x y (z i) = ev x y (z j)
    · unfold step; rw [if_pos (by simpa [eq])]
      funext w
      by_cases wi : w=i
      · subst w; simp [eq]
      · by_cases wj : w=j
        · subst w; simp [eq]
        · simp [Equiv.swap_apply_of_ne_of_ne wi wj]
    · unfold step; rw [if_neg (by simp [Function.comp_def]; omega)]; rfl
  · split at h
    · rename_i hj
      obtain rfl := Option.some.inj h
      have order := alwaysGE_sound hj x y
      rw [map_sub] at order
      unfold step; rw [if_pos (by simp [Function.comp_def]; omega)]
    · contradiction

def sortAff (z : Board Aff) : Option (Board Aff) := do
  let z ← cmpAff z 0 1
  let z ← cmpAff z 2 3
  let z ← cmpAff z 0 2
  let z ← cmpAff z 1 3
  cmpAff z 1 2

lemma sortAff_sound (z t : Board Aff) (h : sortAff z = some t) (x y : ℕ) :
    ev x y ∘ t = zsort (ev x y ∘ z) := by
  unfold sortAff at h
  obtain ⟨z1,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z2,h2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z3,h3,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z4,h4,h⟩ := Option.bind_eq_some_iff.mp h
  rw [cmpAff_sound _ _ _ _ h,cmpAff_sound _ _ _ _ h4,cmpAff_sound _ _ _ _ h3,cmpAff_sound _ _ _ _ h2,cmpAff_sound _ _ _ _ h1]
  rfl

inductive Atom (R : Type*) where
  | eq (x y : R)
  | le (x y : R)

def Atom.Mean : Atom ℤ → Prop
  | .eq x y => x=y
  | .le x y => x≤y

def Atom.map {R S : Type*} (f : R→S) : Atom R → Atom S
  | .eq x y => .eq (f x) (f y)
  | .le x y => .le (f x) (f y)

def Atom.yes : Atom Aff → Bool
  | .eq a b => decide (a=b)
  | .le a b => alwaysGE (b-a)

def Atom.no : Atom Aff → Bool
  | .eq a b => alwaysGT (a-b) || alwaysGT (b-a)
  | .le a b => alwaysGT (a-b)

lemma atom_yes {at' : Atom Aff} (h : at'.yes = true) (x y : ℕ) : (at'.map (ev x y)).Mean := by
  cases at' with
  | eq f g => change ev x y f = ev x y g; exact congrArg (ev x y) (of_decide_eq_true h)
  | le f g => have a := alwaysGE_sound h x y; rw [map_sub] at a; change ev x y f ≤ ev x y g; omega

lemma atom_no {at' : Atom Aff} (h : at'.no = true) (x y : ℕ) : ¬(at'.map (ev x y)).Mean := by
  cases at' with
  | eq f g =>
    simp only [Atom.no,Bool.or_eq_true] at h
    rcases h with h|h <;> have a := alwaysGT_sound h x y <;> rw [map_sub] at a <;>
      change ev x y f ≠ ev x y g <;> omega
  | le f g => have a := alwaysGT_sound h x y; rw [map_sub] at a; change ¬ev x y f ≤ ev x y g; omega

open Atom in
def clauses {R : Type*} [AddCommGroup R] (k s : R) (z : Board R) : List (List (Atom R)) :=
  let a:=z 0; let b:=z 1; let c:=z 2; let d:=z 3; let tot:=a+b+c+d
  let l1 := eq tot (7 • k+s); let l3 := eq tot (7 • k+3 • s); let l5 := eq tot (7 • k+5 • s)
  [[eq a b,eq c d],
   [eq a b,eq a c,eq d (a+4 • k+2 • s),le a k],
   [l1,eq a 0,eq b 0,eq c (k-2 • s),eq d (6 • k+3 • s)],
   [l1,eq a 0,eq b 0,eq c k,eq d (6 • k+s)],
   [l1,eq a s,eq b k,eq c (3 • k),eq d (3 • k)],
   [l1,eq (a+b) (k-s),eq c (3 • k+s),eq d (3 • k+s)],
   [l1,eq a (k-s),eq b k,le k c,le c (k+2 • s)],
   [l1,eq a k,eq b k,le k c,le (2 • c) (3 • k-s)],
   [l3,eq a 0,eq b 0,eq c (k-s),eq d (6 • k+4 • s)],
   [l3,eq a k,eq b k,le k c,le c (k+2 • s)],
   [l5,eq a 0,eq b 0,eq c k,eq d (6 • k+5 • s)],
   [eq a 0,eq b (2 • k+s),eq c (2 • k+s),eq d (4 • k+2 • s)]]

lemma clauses_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (k s : R) (z : Board R) :
    (clauses k s z).map (List.map (Atom.map f)) = clauses (f k) (f s) (f ∘ z) := by
  simp [clauses,Atom.map]

def Means (cs : List (List (Atom ℤ))) : Prop := ∃ c∈cs, ∀ a∈c, a.Mean

set_option maxHeartbeats 2000000 in
lemma clauses_mean (k : ℤ) (z : Board ℤ) :
    Means (clauses k 1 z) ↔ sortedCases k (z 0) (z 1) (z 2) (z 3) := by
  simp only [Means,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
    forall_eq_or_imp,forall_eq,clauses,Atom.Mean,nsmul_eq_mul,Int.cast_ofNat_Int,mul_one,sortedCases,
    and_or_left,or_assoc,and_assoc]

def yesAllowed (k : Aff) (z : Board Aff) : Bool :=
  match sortAff z with
  | none => false
  | some s => (clauses k one s).any (fun c => c.all Atom.yes)

def noAllowed (k : Aff) (z : Board Aff) : Bool :=
  match sortAff z with
  | none => false
  | some s => (clauses k one s).all (fun c => c.any Atom.no)

lemma yesAllowed_sound (k : Aff) (z : Board Aff) (h : yesAllowed k z = true) (x y : ℕ) :
    Allowed (ev x y k) (ev x y ∘ z) := by
  unfold yesAllowed at h
  split at h
  · contradiction
  · rename_i s hs
    rw [allowed_iff_sorted,←sortAff_sound _ _ hs,←clauses_mean,←ev_one x y,←clauses_map]
    obtain ⟨c,bel,hc⟩ := List.any_eq_true.mp h
    refine ⟨c.map (Atom.map (ev x y)),List.mem_map_of_mem bel,?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact atom_yes (List.all_eq_true.mp hc _ hb) _ _

lemma noAllowed_sound (k : Aff) (z : Board Aff) (h : noAllowed k z = true) (x y : ℕ) :
    ¬ Allowed (ev x y k) (ev x y ∘ z) := by
  unfold noAllowed at h
  split at h
  · contradiction
  · rename_i s hs
    rw [allowed_iff_sorted,←sortAff_sound _ _ hs,←clauses_mean,←ev_one x y,←clauses_map]
    intro ⟨cl,mem,yes⟩
    obtain ⟨c,bel,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,ha,hn⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ bel)
    exact atom_no hn x y (yes _ (List.mem_map_of_mem ha))

end PebbleH4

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

namespace PebbleH4

lemma allowed_reordered {k : ℤ} {z w : Board ℤ} (h : Reordered z w) (ha : Allowed k w) : Allowed k z := by
  obtain ⟨a,b,c,d,ab,bc,cd,hs,ok⟩ := ha
  exact ⟨a,b,c,d,ab,bc,cd,h.trans hs,ok⟩

lemma zmove_comp (k : ℤ) (w : Board ℤ) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    zmove k (w ∘ e) i j = zmove k w (e i) (e j) ∘ e := by
  ext v; simp [zmove,Equiv.apply_eq_iff_eq]

lemma zsafe_reordered {k : ℤ} {z w : Board ℤ} (h : Reordered z w) (hw : ZSafe k w) : ZSafe k z := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨i,j,ij,legal,safe⟩ := hw
  refine ⟨e.symm i,e.symm j,fun he => ij (e.symm.injective he),by simpa,?_⟩
  intro u v uv leg allow
  rw [zmove_comp] at leg allow
  simp only [Equiv.apply_symm_apply,Function.comp_apply] at leg allow
  rw [zmove_comp] at allow
  exact safe (e u) (e v) (fun g => uv (e.injective g)) leg (allowed_reordered (Reordered.symm ⟨e,rfl⟩) allow)

end PebbleH4

namespace PebbleH4
open OMA.S_oeis_a347637

def NAllowed (k : ℕ) (c : Position) : Prop :=
    let T := ∑ i, c i
    let permuted := fun p : Position => ∃ e : Equiv.Perm (Fin 4), c = p ∘ e
    ((c 0 = c 1 ∧ c 2 = c 3) ∨ (c 0 = c 2 ∧ c 1 = c 3) ∨ (c 0 = c 3 ∧ c 1 = c 2)) ∨
    (∃ t ≤ k, permuted ![t, t, t, t + 4 * k + 2]) ∨
    (T = 7 * k + 1 ∧ (
      permuted ![0, 0, k - 2, 6 * k + 3] ∨ permuted ![0, 0, k, 6 * k + 1] ∨
      permuted ![1, k, 3 * k, 3 * k] ∨
      (∃ a b : ℕ, a + b = k - 1 ∧ permuted ![a, b, 3 * k + 1, 3 * k + 1]) ∨
      (∃ t ≤ 2, permuted ![k - 1, k, k + t, 4 * k + 2 - t]) ∨
      (∃ a : ℕ, k ≤ a ∧ 2 * a ≤ 3 * k - 1 ∧ permuted ![k, k, a, 5 * k + 1 - a]))) ∨
    (T = 7 * k + 3 ∧ (permuted ![0, 0, k - 1, 6 * k + 4] ∨
      ∃ t ≤ 2, permuted ![k, k, k + t, 4 * k + 3 - t])) ∨
    (T = 7 * k + 5 ∧ permuted ![0, 0, k, 6 * k + 5]) ∨
    permuted ![0, 2 * k + 1, 2 * k + 1, 4 * k + 2]

def PairZ {R : Type*} (z : Board R) : Prop :=
  (z 0=z 1 ∧ z 2=z 3) ∨ (z 0=z 2 ∧ z 1=z 3) ∨ (z 0=z 3 ∧ z 1=z 2)

private theorem reordered_trans {R : Type*} {x y z : Board R}
    (xy : Reordered x y) (yz : Reordered y z) : Reordered x z := by
  obtain ⟨e,rfl⟩ := xy
  obtain ⟨f,rfl⟩ := yz
  exact ⟨e.trans f,rfl⟩

private theorem pair_of_canonical {R : Type*} (z : Board R) (a c : R)
    (perm : Reordered z ![a,a,c,c]) : PairZ z := by
  obtain ⟨e,rfl⟩ := perm
  let tag : Fin 4 → Bool := ![false,false,true,true]
  have help : ∀ e : Equiv.Perm (Fin 4), PairZ (tag ∘ e) := by unfold PairZ; decide
  have lookup (i : Fin 4) : (![a,a,c,c] : Board R) i = if tag i then c else a := by
    fin_cases i <;> rfl
  unfold PairZ at *
  simp only [Function.comp_apply] at *
  simp only [lookup]
  rcases help e with ⟨h,l⟩|⟨h,l⟩|⟨h,l⟩
  · left; rw [h,l]; exact ⟨rfl,rfl⟩
  · right;left; rw [h,l]; exact ⟨rfl,rfl⟩
  · right;right; rw [h,l]; exact ⟨rfl,rfl⟩

theorem sparse_of_allowed_not_paired (k : ℤ) (z : Board ℤ) (_hk : 9≤k) (pos : ∀ i,0≤z i)
    (ok : Allowed k z) (no : ¬PairZ z) :
    ∃ q : Fin 15, ∃ t : ℤ, 0≤t ∧ 0≤guard q k t 1 ∧ Reordered z (shape q k t 1) := by
  obtain ⟨a,b,c,d,ab,bc,cd,r,sc⟩ := ok
  have za : 0≤a := by
    obtain ⟨e,he⟩ := r
    have h := pos (e.symm 0)
    simpa [he] using h
  rcases sc with pair | triple | ⟨total,fixed⟩ | ⟨total,mixed⟩ | last | rigid
  · rcases pair with ⟨rfl,rfl⟩; exact (no (pair_of_canonical _ _ _ r)).elim
  · obtain ⟨h1,h2,h3,h4⟩ := triple
    refine ⟨0,a,by omega,by simp [guard] <;> omega,?_⟩
    convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
  · rcases fixed with h|h|h|h|h|h
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨1,0,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨2,0,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨3,0,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2⟩ := h
      refine ⟨4,a,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      have possibilities : c=k ∨ c=k+1 ∨ c=k+2 := by omega
      rcases possibilities with h|h|h
      · refine ⟨5,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
      · refine ⟨6,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
      · refine ⟨7,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨8,c-k,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
  · rcases mixed with h|h
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨9,0,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      have possibilities : c=k ∨ c=k+1 ∨ c=k+2 := by omega
      rcases possibilities with h|h|h
      · refine ⟨10,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
      · refine ⟨11,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
      · refine ⟨12,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
  · obtain ⟨total,h0,h1,h2,h3⟩ := last
    refine ⟨13,0,by omega,by simp [guard] <;> omega,?_⟩
    convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
  · obtain ⟨h0,h1,h2,h3⟩ := rigid
    refine ⟨14,0,by omega,by simp [guard] <;> omega,?_⟩
    convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)

private theorem cast_reorder (k : ℕ) {p : Position} (a b c d : ℕ)
    (ab : a≤b) (bc : b≤c) (cd : c≤d) (sc : sortedCases k a b c d)
    (r : Reordered p ![a,b,c,d]) : Allowed k (fun i => (p i : ℤ)) := by
  refine ⟨a,b,c,d,by exact_mod_cast ab,by exact_mod_cast bc,by exact_mod_cast cd,?_,sc⟩
  obtain ⟨e,rfl⟩ := r
  refine ⟨e,?_⟩; funext i
  change ((![a,b,c,d] (e i) : ℕ) : ℤ)=![↑a,↑b,↑c,↑d] (e i)
  generalize e i=j; fin_cases j <;> rfl

private theorem perm_pair_sorted (p : Position) (hp : PairZ p) :
    ∃ a b : ℕ, a≤b ∧ Reordered p ![a,a,b,b] := by
  rcases hp with ⟨h,l⟩ | ⟨h,l⟩ | ⟨h,l⟩
  · by_cases H : p 0 ≤ p 2
    · let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 0,p 2,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
    · let f : Fin 4 → Fin 4 := ![2,3,0,1]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 2,p 0,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
  · by_cases H : p 0 ≤ p 1
    · let f : Fin 4 → Fin 4 := ![0,2,1,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 0,p 1,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
    · let f : Fin 4 → Fin 4 := ![2,0,3,1]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 1,p 0,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
  · by_cases H : p 0 ≤ p 1
    · let f : Fin 4 → Fin 4 := ![0,2,3,1]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 0,p 1,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
    · let f : Fin 4 → Fin 4 := ![2,0,1,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 1,p 0,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]

private theorem allowed_of_nat (k : ℕ) (hk : 9≤k) (p : Position) (h : NAllowed k p) :
    Allowed k (fun i => (p i : ℤ)) := by
  rcases h with pair | triple | ⟨total,fixed⟩ | ⟨total,mixed⟩ | ⟨total,last⟩ | rigid
  · obtain ⟨a,b,le,r⟩ := perm_pair_sorted p pair
    exact cast_reorder k a a b b (by omega) le (by omega) (Or.inl ⟨rfl,rfl⟩) r
  · obtain ⟨t,le,h⟩ := triple
    apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
    exact Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega))
  · rcases fixed with h|h|h|h|h|h
    · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inl (by push_cast <;> (try simp) <;> omega)⟩))
    · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega))⟩))
    · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega)))⟩))
    · obtain ⟨a,b,eq,r⟩ := h
      by_cases ab : a≤b
      · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ r
        exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega))))⟩))
      · have swapped : Reordered p ![b,a,3*k+1,3*k+1] := by
          apply reordered_trans r
          refine ⟨Equiv.swap 0 1,?_⟩
          funext i; fin_cases i <;> rfl
        apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ swapped
        exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega))))⟩))
    · obtain ⟨t,ht,r⟩ := h
      apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ r
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega)))))⟩))
    · obtain ⟨a,lo,hi,r⟩ := h
      apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ r
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by push_cast <;> (try simp) <;> omega))))))⟩))
  · rcases mixed with h|h
    · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inl (by push_cast <;> (try simp) <;> omega)⟩)))
    · obtain ⟨t,ht,r⟩ := h
      apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ r
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (by push_cast <;> (try simp) <;> omega)⟩)))
  · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ last
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega)))))
  · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ rigid
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by push_cast <;> (try simp) <;> omega))))))

private def natShape (q : Fin 15) (k t : ℕ) : Position :=
  match q.val with
  | 0 => ![t,t,t,t+4*k+2]
  | 1 => ![0,0,k-2,6*k+3]
  | 2 => ![0,0,k,6*k+1]
  | 3 => ![1,k,3*k,3*k]
  | 4 => ![t,k-1-t,3*k+1,3*k+1]
  | 5 => ![k-1,k,k+0,4*k+2-0]
  | 6 => ![k-1,k,k+1,4*k+2-1]
  | 7 => ![k-1,k,k+2,4*k+2-2]
  | 8 => ![k,k,k+t,5*k+1-(k+t)]
  | 9 => ![0,0,k-1,6*k+4]
  | 10 => ![k,k,k+0,4*k+3-0]
  | 11 => ![k,k,k+1,4*k+3-1]
  | 12 => ![k,k,k+2,4*k+3-2]
  | 13 => ![0,0,k,6*k+5]
  | _ => ![0,2*k+1,2*k+1,4*k+2]

private theorem nat_from_template (k : ℕ) (hk : 9≤k) (p : Position) (q : Fin 15) (t : ℤ)
    (ht : 0≤t) (g : 0≤guard q (k:ℤ) t 1)
    (r : Reordered (fun i => (p i : ℤ)) (shape q (k:ℤ) t 1)) : NAllowed k p := by
  let n := t.toNat
  have nt : (n:ℤ)=t := Int.toNat_of_nonneg ht
  have rz : ∀ i,shape q (k:ℤ) t 1 i=(natShape q k n i : ℤ) := by
    intro i
    fin_cases q <;> fin_cases i <;> simp [natShape,shape,guard] at * <;> omega
  have rn : Reordered p (natShape q k n) := by
    obtain ⟨e,he⟩ := r
    refine ⟨e,?_⟩; funext i
    have hi := congrFun he i
    change (p i : ℤ)=shape q (k:ℤ) t 1 (e i) at hi
    rw [rz] at hi
    exact_mod_cast hi
  have tot : (∑ i,p i)=∑ i,natShape q k n i := by
    obtain ⟨e,he⟩ := rn
    rw [he]
    exact Equiv.sum_comp e _
  fin_cases q
  · simp [guard] at g
    exact Or.inr (Or.inl ⟨n,by omega,rn⟩)
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inl rn⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inl rn)⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inl rn))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inl ⟨n,k-1-n,by omega,rn⟩)))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,rn⟩))))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1,by decide,rn⟩))))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2,by decide,rn⟩))))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨k+n,by omega,by omega,rn⟩)))))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+3 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inl rn⟩)))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+3 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr ⟨0,by decide,rn⟩⟩)))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+3 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr ⟨1,by decide,rn⟩⟩)))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+3 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr ⟨2,by decide,rn⟩⟩)))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+5 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,rn⟩))))
  · simp [guard] at g
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rn)))))

theorem allowed_cast_iff (k : ℕ) (hk : 9≤k) (p : Position) :
    Allowed (k:ℤ) (fun i => (p i : ℤ)) ↔ NAllowed k p := by
  refine ⟨?_,allowed_of_nat k hk p⟩
  intro ok
  by_cases paired : PairZ (fun i => (p i : ℤ))
  · left; simpa [PairZ] using paired
  obtain ⟨q,t,ht,g,r⟩ := sparse_of_allowed_not_paired (k:ℤ) _ (by exact_mod_cast hk)
    (fun _ => Int.natCast_nonneg _) ok paired
  exact nat_from_template k hk p q t ht g r

end PebbleH4

namespace PebbleH4
open OMA.S_oeis_a347637

def NSafe (k : ℕ) (c : Position) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ k + 1 ≤ c i ∧ ∀ u v : Fin 4, u ≠ v →
    k + 1 ≤ move k c i j u → ¬ NAllowed k (move k (move k c i j) u v)

private theorem cast_move (k : ℕ) (c : Position) (i j : Fin 4) (legal : k+1≤c i) :
    (fun w => (move k c i j w : ℤ)) = zmove k (fun w => (c w : ℤ)) i j := by
  funext w
  by_cases wi : w=i
  · subst w
    simp [move,zmove,Nat.cast_sub legal]; omega
  · by_cases wj : w=j
    · subst w; simp [move,zmove,wi]
    · simp [move,zmove,wi,wj]

theorem nat_safe_of_zsafe (k : ℕ) (hk : 9≤k) (c : Position)
    (h : ZSafe k (fun w => (c w:ℤ))) : NSafe k c := by
  obtain ⟨i,j,ij,legal,answers⟩ := h
  change (k:ℤ)+1 ≤ (c i:ℤ) at legal
  have li : k+1≤c i := by exact_mod_cast legal
  refine ⟨i,j,ij,li,?_⟩
  intro u v uv lu ok
  have cast₁ := cast_move k c i j li
  have cast₂ := cast_move k (move k c i j) u v lu
  have ok' := (allowed_cast_iff k hk _).mpr ok
  rw [cast₂,cast₁] at ok'
  apply answers u v uv _ ok'
  rw [←cast₁]
  change (k:ℤ)+1 ≤ (move k c i j u:ℤ)
  exact_mod_cast lu

private theorem triple_allowed (k : ℕ) (c : Position) (h : PebbleClosure.triple k c) :
    NAllowed k c := by
  obtain ⟨p,t,le,one,others⟩ := h
  right; left
  let e := Equiv.swap p (3 : Fin 4)
  have ep : e p = 3 := Equiv.swap_apply_left p 3
  have eh (w : Fin 4) : e w=3 ↔ w=p := by
    rw [←ep,Equiv.apply_eq_iff_eq]
  have vec (w:Fin 4) : (![t,t,t,t+4*k+2] : Position) w =
      if w=3 then t+4*k+2 else t := by fin_cases w <;> rfl
  refine ⟨t,le,e,?_⟩
  funext w
  change c w=(![t,t,t,t+4*k+2] : Position) (e w)
  rw [vec, if_congr (eh w) rfl rfl]
  split <;> rename_i hw
  · simpa [hw] using one
  · exact others w hw

private theorem inverse_trajectory (k t : ℤ) (q : Fin 15) (z : Board ℤ)
    (i j u v : Fin 4) (ij : i≠j) (uv : u≠v)
    (h : Reordered (zmove k (zmove k z i j) u v) (shape q k t 1)) :
    ∃ m n : Ix, Reordered z (start q m n k t 1) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨m,sm,dm⟩ := has_index (e i) (e j) (fun a => ij (e.injective a))
  obtain ⟨n,sn,dn⟩ := has_index (e u) (e v) (fun a => uv (e.injective a))
  refine ⟨m,n,e,?_⟩
  funext w
  have hew := congrFun he w
  simp only [zmove,Function.comp_apply] at hew
  simp only [Function.comp_apply,start,rev,offset,sm,dm,sn,dn,Equiv.apply_eq_iff_eq]
  omega

theorem h4_of_cases_at (k : ℕ) (hk : 9≤k)
    (cert : ∀ (q : Fin 15) (m n : Ix) (t : ℕ), Case q m n (k:ℤ) (t:ℤ))
    (c : Position) (total : 7*k+3 ≤ ∑ i,c i) (none : ¬NAllowed k c) : NSafe k c := by
  classical
  obtain ⟨i,j,ij,li,no_pair⟩ :=
    PebbleClosure.structural_seven k (by omega) c total (fun h => none (Or.inl h))
      (fun h => none (triple_allowed k c h))
  by_cases done : ∀ u v : Fin 4, u≠v → k+1≤ move k c i j u →
        ¬NAllowed k (move k (move k c i j) u v)
  · exact ⟨i,j,ij,li,done⟩
  push_neg at done
  obtain ⟨u,v,uv,lu,ok⟩ := done
  let d := move k (move k c i j) u v
  have no : ¬PairZ (fun w => (d w:ℤ)) := by
    simpa [PairZ,PebbleClosure.Pair,d] using no_pair u v uv lu
  obtain ⟨q,t,ht,gr,perm⟩ := sparse_of_allowed_not_paired (k:ℤ)
    (fun w=>(d w:ℤ)) (by exact_mod_cast hk) (by intro w; exact_mod_cast Nat.zero_le (d w))
    ((allowed_cast_iff k hk d).mpr ok) no
  let z : Board ℤ := fun w => (c w:ℤ)
  change Reordered (fun w => (move k (move k c i j) u v w : ℤ)) _ at perm
  rw [cast_move k _ u v lu,cast_move k c i j li] at perm
  obtain ⟨m,n,per⟩ := inverse_trajectory (k:ℤ) t q z i j u v ij uv perm
  let B : Board ℤ := start q m n (k:ℤ) t 1
  change Reordered z B at per
  obtain ⟨e,he⟩ := per
  have nonneg (w) : 0≤B w := by
    have h : 0≤z (e.symm w) := by dsimp [z]; omega
    simpa only [he,Function.comp_apply,Equiv.apply_symm_apply] using h
  have sameMass : mass B = mass z := by
    have eq : ∑ w,z w=∑ w,B w := by rw [he]; exact Equiv.sum_comp e B
    simpa only [mass,Fin.sum_univ_four] using eq.symm
  have large : 7*(k:ℤ)+3 ≤ mass B := by
    rw [sameMass]
    rw [Fin.sum_univ_four] at total
    dsimp [mass,z]
    exact_mod_cast total
  have cert' := cert q m n t.toNat
  rw [Int.toNat_of_nonneg ht] at cert'
  rcases cert' gr nonneg large with allowed|safe
  · exact False.elim (none ((allowed_cast_iff k hk c).mp (allowed_reordered ⟨e,he⟩ allowed)))
  · exact nat_safe_of_zsafe k hk c (zsafe_reordered ⟨e,he⟩ safe)

theorem h4_of_cases (cert : ∀ k : ℕ, Odd k → 9≤k →
    ∀ (q : Fin 15) (m n : Ix) (t : ℕ), Case q m n (k:ℤ) (t:ℤ)) :
    OMA.R_oeis_a347637_R1.H4 := by
  change ∀ k : ℕ, Odd k → 9≤k → ∀ c : Position, Even (∑ i,c i) →
    7*k+3≤∑ i,c i → ¬NAllowed k c → NSafe k c
  intro k odd hk c _ total no
  exact h4_of_cases_at k hk (cert k odd hk) c total no

end PebbleH4

namespace PebbleH4
def cert0_0 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 2)) (.split 1 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 9)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 1))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 1))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 1)))) (.leaf 1)))) (.split 0 (.split 1 (.leaf 12) (.leaf 1)) (.split 0 (.split 1 (.leaf 12) (.leaf 1)) (.leaf 1)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 1)))) (.leaf 12)) (.leaf 12),
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))))))) (.leaf 9)) (.leaf 12)),
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))) (.leaf 12)) (.leaf 12)),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))) (.leaf 12)))),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 2))))))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_0 : ∀ n : Ix, checkTree 0 0 n kval tval (cert0_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_1 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 2)) (.split 1 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 9)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.leaf 9)) (.leaf 9))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 0))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0))))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 0)))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 0)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 0)))))) (.leaf 12)) (.leaf 12),
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))) (.leaf 12)) (.leaf 12)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 0)))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 9) (.split 0 (.leaf 9) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))) (.leaf 2)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 2)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 2)))))))))) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))))))))) (.leaf 9)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 0))) (.split 1 (.split 0 (.leaf 12) (.leaf 11)) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 11))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 2))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.split 0 (.split 1 (.leaf 12) (.leaf 9)) (.leaf 9)))) (.split 0 (.split 1 (.leaf 12) (.leaf 2)) (.split 0 (.split 1 (.leaf 12) (.leaf 2)) (.leaf 2)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 2))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 2))) (.split 0 (.split 1 (.leaf 12) (.leaf 2)) (.split 0 (.split 1 (.leaf 12) (.leaf 2)) (.leaf 2)))))) (.leaf 0)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 2))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))) (.split 1 (.leaf 12) (.leaf 9)))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_1 : ∀ n : Ix, checkTree 0 1 n kval tval (cert0_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_2 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 1))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 1))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 1)))) (.leaf 1)))) (.split 0 (.split 1 (.leaf 12) (.leaf 1)) (.split 0 (.split 1 (.leaf 12) (.leaf 1)) (.leaf 1)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 1)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 0))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0))))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 0)))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 0)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 0)))))) (.leaf 12)) (.leaf 12),
.leaf 13,
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))) (.leaf 12)))),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 11)) (.split 1 (.leaf 11) (.leaf 11))) (.leaf 11)) (.leaf 11)) (.leaf 0)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 7) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.split 0 (.split 1 (.leaf 12) (.leaf 11)) (.leaf 11)))))) (.leaf 7)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 10)) (.split 1 (.leaf 10) (.leaf 10))) (.leaf 10)) (.leaf 10)) (.leaf 1)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 10) (.split 0 (.leaf 10) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12)))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12))))))))))) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))))))))) (.leaf 10)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 0))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 0))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 0)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 1))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 1))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))) (.leaf 10)))) (.split 0 (.split 1 (.leaf 12) (.leaf 1)) (.split 0 (.split 1 (.leaf 12) (.leaf 1)) (.leaf 1)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 1)))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_2 : ∀ n : Ix, checkTree 0 2 n kval tval (cert0_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_3 : Ix → Tree := ![
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))))))) (.leaf 9)) (.leaf 12)),
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))) (.leaf 12)) (.leaf 12)),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))) (.leaf 12)))),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 5)) (.split 1 (.leaf 10) (.leaf 10))) (.leaf 10)) (.leaf 10)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 4))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 4))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 4)))) (.leaf 4)))) (.split 0 (.split 1 (.leaf 12) (.leaf 4)) (.split 0 (.split 1 (.leaf 12) (.leaf 4)) (.leaf 4)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 4)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 5))))))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_3 : ∀ n : Ix, checkTree 0 3 n kval tval (cert0_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_4 : Ix → Tree := ![
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))) (.leaf 12)) (.leaf 12)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 0)))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 5)) (.split 1 (.leaf 10) (.leaf 10))) (.leaf 10)) (.leaf 10)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.leaf 10)) (.leaf 10))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 3))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3))))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 3)))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 3)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 3)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 3))) (.split 1 (.split 0 (.leaf 12) (.leaf 11)) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 11))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 10) (.split 0 (.leaf 10) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))) (.leaf 5)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12)))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.leaf 5)) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.leaf 5)))))))))) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))))))))) (.leaf 10)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 5))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.split 0 (.split 1 (.leaf 12) (.leaf 10)) (.leaf 10)))) (.split 0 (.split 1 (.leaf 12) (.leaf 5)) (.split 0 (.split 1 (.leaf 12) (.leaf 5)) (.leaf 5)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 5))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 5))) (.split 0 (.split 1 (.leaf 12) (.leaf 5)) (.split 0 (.split 1 (.leaf 12) (.leaf 5)) (.leaf 5)))))) (.leaf 3)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 5))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))) (.split 1 (.leaf 12) (.leaf 10)))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_4 : ∀ n : Ix, checkTree 0 4 n kval tval (cert0_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_5 : Ix → Tree := ![
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))) (.leaf 12)))),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 11)) (.split 1 (.leaf 11) (.leaf 11))) (.leaf 11)) (.leaf 11)) (.leaf 0)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 4))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 4))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 4)))) (.leaf 4)))) (.split 0 (.split 1 (.leaf 12) (.leaf 4)) (.split 0 (.split 1 (.leaf 12) (.leaf 4)) (.leaf 4)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 4)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 3))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3))))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 3)))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 3)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 3)))))) (.leaf 12)) (.leaf 12),
.leaf 13,
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 6) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.split 0 (.split 1 (.leaf 12) (.leaf 11)) (.leaf 11)))))) (.leaf 6)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 9)) (.split 1 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 9)) (.leaf 4)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 3))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 3))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 3)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 9) (.split 0 (.leaf 9) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12))))))))))) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))))))))) (.leaf 9)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 4))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.split 0 (.split 1 (.leaf 12) (.leaf 9)) (.leaf 9)))) (.split 0 (.split 1 (.leaf 12) (.leaf 4)) (.split 0 (.split 1 (.leaf 12) (.leaf 4)) (.leaf 4)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 4)))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_5 : ∀ n : Ix, checkTree 0 5 n kval tval (cert0_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_6 : Ix → Tree := ![
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 9) (.split 0 (.leaf 9) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))) (.leaf 2)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 2)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 2)))))))))) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 2))))))))))) (.leaf 9)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 7) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.split 0 (.split 1 (.leaf 12) (.leaf 11)) (.leaf 11)))))) (.leaf 7)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 3))) (.split 1 (.split 0 (.leaf 12) (.leaf 11)) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 11))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 12) (.leaf 11)) (.leaf 12)) (.leaf 12)),
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 12) (.leaf 11)) (.leaf 12)) (.leaf 12)),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 7)))))) (.leaf 12)) (.leaf 12),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 12)))),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 8))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_6 : ∀ n : Ix, checkTree 0 6 n kval tval (cert0_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_7 : Ix → Tree := ![
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 0))) (.split 1 (.split 0 (.leaf 12) (.leaf 11)) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 11))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 10) (.split 0 (.leaf 10) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))) (.leaf 5)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12)))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.leaf 5)) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.leaf 5)))))))))) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 5))))))))))) (.leaf 10)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 6) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.split 0 (.split 1 (.leaf 12) (.leaf 11)) (.leaf 11)))))) (.leaf 6)) (.leaf 12),
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 12) (.leaf 11)) (.leaf 12)) (.leaf 12)),
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 12) (.leaf 11)) (.leaf 12)) (.leaf 12)),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 6))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 6)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 6))) (.split 0 (.split 1 (.leaf 12) (.leaf 6)) (.leaf 6)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 8))))))))) (.leaf 12)) (.leaf 12),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 12)))),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_7 : ∀ n : Ix, checkTree 0 7 n kval tval (cert0_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_8 : Ix → Tree := ![
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 2))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.split 0 (.split 1 (.leaf 12) (.leaf 9)) (.leaf 9)))) (.split 0 (.split 1 (.leaf 12) (.leaf 2)) (.split 0 (.split 1 (.leaf 12) (.leaf 2)) (.leaf 2)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 2))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 2))) (.split 0 (.split 1 (.leaf 12) (.leaf 2)) (.split 0 (.split 1 (.leaf 12) (.leaf 2)) (.leaf 2)))))) (.leaf 0)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 10)) (.split 1 (.leaf 10) (.leaf 10))) (.leaf 10)) (.leaf 10)) (.leaf 1)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 13) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 5))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.split 0 (.split 1 (.leaf 12) (.leaf 10)) (.leaf 10)))) (.split 0 (.split 1 (.leaf 12) (.leaf 5)) (.split 0 (.split 1 (.leaf 12) (.leaf 5)) (.leaf 5)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 5))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 5))) (.split 0 (.split 1 (.leaf 12) (.leaf 5)) (.split 0 (.split 1 (.leaf 12) (.leaf 5)) (.leaf 5)))))) (.leaf 3)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 9)) (.split 1 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 9)) (.leaf 4)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 7)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 6))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 6)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 6))) (.split 0 (.split 1 (.leaf 12) (.leaf 6)) (.leaf 6)))))) (.leaf 12)) (.leaf 12),
.leaf 13,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 6))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.split 0 (.split 1 (.leaf 12) (.leaf 10)) (.leaf 10)))) (.split 0 (.split 1 (.leaf 12) (.leaf 6)) (.split 0 (.split 1 (.leaf 12) (.leaf 6)) (.leaf 6)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 6)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 7))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.split 0 (.split 1 (.leaf 12) (.leaf 9)) (.leaf 9)))) (.split 0 (.split 1 (.leaf 12) (.leaf 7)) (.split 0 (.split 1 (.leaf 12) (.leaf 7)) (.leaf 7)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 7)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 9) (.split 0 (.leaf 9) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))))))))))) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))))))))) (.leaf 9)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_8 : ∀ n : Ix, checkTree 0 8 n kval tval (cert0_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_9 : Ix → Tree := ![
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 10) (.split 0 (.leaf 10) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12)))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12))))))))))) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.split 1 (.leaf 0) (.leaf 12)))))))))))) (.leaf 10)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 5))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 3))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 3))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.split 0 (.split 1 (.leaf 12) (.leaf 3)) (.leaf 3)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 3)))) (.leaf 12)) (.leaf 12),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 12)))),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 8))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 6))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.split 0 (.split 1 (.leaf 12) (.leaf 10)) (.leaf 10)))) (.split 0 (.split 1 (.leaf 12) (.leaf 6)) (.split 0 (.split 1 (.leaf 12) (.leaf 6)) (.leaf 6)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 6)))) (.leaf 12)) (.leaf 12),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))) (.leaf 12)))) (.leaf 12)))),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.leaf 12)))) (.leaf 12)))),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))) (.leaf 12)))) (.leaf 12))))]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_9 : ∀ n : Ix, checkTree 0 9 n kval tval (cert0_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_10 : Ix → Tree := ![
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 2))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 0))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 0))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.leaf 11)))) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.split 0 (.split 1 (.leaf 12) (.leaf 0)) (.leaf 0)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 0)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 9) (.split 0 (.leaf 9) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12))))))))))) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.leaf 12)))))))))))) (.leaf 9)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 8))))))))) (.leaf 12)) (.leaf 12),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11))) (.leaf 12)))),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 7))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.split 0 (.split 1 (.leaf 12) (.leaf 9)) (.leaf 9)))) (.split 0 (.split 1 (.leaf 12) (.leaf 7)) (.split 0 (.split 1 (.leaf 12) (.leaf 7)) (.leaf 7)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 7)))) (.leaf 12)) (.leaf 12),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 11)))) (.leaf 12)))) (.leaf 12)))),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))) (.leaf 12)))) (.leaf 12)))),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))) (.leaf 12)))) (.leaf 12))))]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_10 : ∀ n : Ix, checkTree 0 10 n kval tval (cert0_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert0_11 : Ix → Tree := ![
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 2))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))) (.split 1 (.leaf 12) (.leaf 9)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 1))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 1))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))) (.leaf 10)))) (.split 0 (.split 1 (.leaf 12) (.leaf 1)) (.split 0 (.split 1 (.leaf 12) (.leaf 1)) (.leaf 1)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 1)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 5))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))) (.split 1 (.leaf 12) (.leaf 10)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 4))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))) (.split 0 (.split 1 (.leaf 12) (.leaf 9)) (.leaf 9)))) (.split 0 (.split 1 (.leaf 12) (.leaf 4)) (.split 0 (.split 1 (.leaf 12) (.leaf 4)) (.leaf 4)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 4)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 9) (.split 0 (.leaf 9) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))))))))))) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 6) (.leaf 12)))))))))))) (.leaf 9)) (.leaf 12),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 10)))) (.leaf 12)))) (.leaf 12)))),
.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))) (.leaf 12)))) (.leaf 12)))),
.split 1 (.leaf 12) (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 9)))))))) (.leaf 12)) (.leaf 12))]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid0_11 : ∀ n : Ix, checkTree 0 11 n kval tval (cert0_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases0 (m n : Ix) (u v : ℕ) : Case 0 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 0 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 0 n kval tval _ (valid0_0 n) u v)
  · change Case 0 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 1 n kval tval _ (valid0_1 n) u v)
  · change Case 0 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 2 n kval tval _ (valid0_2 n) u v)
  · change Case 0 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 3 n kval tval _ (valid0_3 n) u v)
  · change Case 0 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 4 n kval tval _ (valid0_4 n) u v)
  · change Case 0 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 5 n kval tval _ (valid0_5 n) u v)
  · change Case 0 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 6 n kval tval _ (valid0_6 n) u v)
  · change Case 0 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 7 n kval tval _ (valid0_7 n) u v)
  · change Case 0 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 8 n kval tval _ (valid0_8 n) u v)
  · change Case 0 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 9 n kval tval _ (valid0_9 n) u v)
  · change Case 0 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 10 n kval tval _ (valid0_10 n) u v)
  · change Case 0 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 0 11 n kval tval _ (valid0_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert1_0 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 1,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_0 : ∀ n : Ix, checkTree 1 0 n kval tval (cert1_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_1 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 12,
.leaf 2,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_1 : ∀ n : Ix, checkTree 1 1 n kval tval (cert1_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_2 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 0,
.leaf 4,
.leaf 12,
.leaf 0,
.leaf 7,
.leaf 12,
.leaf 0,
.leaf 10,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_2 : ∀ n : Ix, checkTree 1 2 n kval tval (cert1_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_3 : Ix → Tree := ![
.leaf 9,
.leaf 12,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_3 : ∀ n : Ix, checkTree 1 3 n kval tval (cert1_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_4 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 5,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_4 : ∀ n : Ix, checkTree 1 4 n kval tval (cert1_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_5 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 3,
.leaf 12,
.leaf 9,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_5 : ∀ n : Ix, checkTree 1 5 n kval tval (cert1_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_6 : Ix → Tree := ![
.leaf 12,
.leaf 11,
.leaf 7,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_6 : ∀ n : Ix, checkTree 1 6 n kval tval (cert1_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_7 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_7 : ∀ n : Ix, checkTree 1 7 n kval tval (cert1_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_8 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 13]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_8 : ∀ n : Ix, checkTree 1 8 n kval tval (cert1_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_9 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 10,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_9 : ∀ n : Ix, checkTree 1 9 n kval tval (cert1_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_10 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_10 : ∀ n : Ix, checkTree 1 10 n kval tval (cert1_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_11 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 13,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid1_11 : ∀ n : Ix, checkTree 1 11 n kval tval (cert1_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases1 (m n : Ix) (u v : ℕ) : Case 1 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 1 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 0 n kval tval _ (valid1_0 n) u v)
  · change Case 1 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 1 n kval tval _ (valid1_1 n) u v)
  · change Case 1 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 2 n kval tval _ (valid1_2 n) u v)
  · change Case 1 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 3 n kval tval _ (valid1_3 n) u v)
  · change Case 1 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 4 n kval tval _ (valid1_4 n) u v)
  · change Case 1 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 5 n kval tval _ (valid1_5 n) u v)
  · change Case 1 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 6 n kval tval _ (valid1_6 n) u v)
  · change Case 1 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 7 n kval tval _ (valid1_7 n) u v)
  · change Case 1 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 8 n kval tval _ (valid1_8 n) u v)
  · change Case 1 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 9 n kval tval _ (valid1_9 n) u v)
  · change Case 1 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 10 n kval tval _ (valid1_10 n) u v)
  · change Case 1 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 11 n kval tval _ (valid1_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert2_0 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_0 : ∀ n : Ix, checkTree 2 0 n kval tval (cert2_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_1 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 4,
.leaf 12,
.leaf 11,
.leaf 7,
.leaf 12,
.leaf 10,
.leaf 10,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_1 : ∀ n : Ix, checkTree 2 1 n kval tval (cert2_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_2 : Ix → Tree := ![
.leaf 12,
.leaf 9,
.leaf 0,
.leaf 4,
.leaf 11,
.leaf 11,
.leaf 8,
.leaf 12,
.leaf 1,
.leaf 11,
.leaf 12,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_2 : ∀ n : Ix, checkTree 2 2 n kval tval (cert2_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_3 : Ix → Tree := ![
.leaf 9,
.leaf 4,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_3 : ∀ n : Ix, checkTree 2 3 n kval tval (cert2_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 11,
.leaf 12,
.leaf 12,
.leaf 10,
.leaf 12,
.leaf 6,
.leaf 9,
.leaf 12,
.leaf 9,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_4 : ∀ n : Ix, checkTree 2 4 n kval tval (cert2_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_5 : Ix → Tree := ![
.leaf 1,
.leaf 11,
.leaf 11,
.leaf 12,
.leaf 10,
.leaf 3,
.leaf 12,
.leaf 8,
.leaf 4,
.leaf 12,
.leaf 11,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_5 : ∀ n : Ix, checkTree 2 5 n kval tval (cert2_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_6 : Ix → Tree := ![
.leaf 12,
.leaf 7,
.leaf 8,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_6 : ∀ n : Ix, checkTree 2 6 n kval tval (cert2_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_7 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 8,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_7 : ∀ n : Ix, checkTree 2 7 n kval tval (cert2_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_8 : Ix → Tree := ![
.leaf 12,
.leaf 10,
.leaf 1,
.leaf 12,
.leaf 9,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 12,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_8 : ∀ n : Ix, checkTree 2 8 n kval tval (cert2_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_9 : Ix → Tree := ![
.leaf 12,
.leaf 10,
.leaf 11,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_9 : ∀ n : Ix, checkTree 2 9 n kval tval (cert2_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_10 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 11,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_10 : ∀ n : Ix, checkTree 2 10 n kval tval (cert2_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_11 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid2_11 : ∀ n : Ix, checkTree 2 11 n kval tval (cert2_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases2 (m n : Ix) (u v : ℕ) : Case 2 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 2 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 0 n kval tval _ (valid2_0 n) u v)
  · change Case 2 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 1 n kval tval _ (valid2_1 n) u v)
  · change Case 2 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 2 n kval tval _ (valid2_2 n) u v)
  · change Case 2 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 3 n kval tval _ (valid2_3 n) u v)
  · change Case 2 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 4 n kval tval _ (valid2_4 n) u v)
  · change Case 2 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 5 n kval tval _ (valid2_5 n) u v)
  · change Case 2 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 6 n kval tval _ (valid2_6 n) u v)
  · change Case 2 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 7 n kval tval _ (valid2_7 n) u v)
  · change Case 2 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 8 n kval tval _ (valid2_8 n) u v)
  · change Case 2 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 9 n kval tval _ (valid2_9 n) u v)
  · change Case 2 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 10 n kval tval _ (valid2_10 n) u v)
  · change Case 2 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 11 n kval tval _ (valid2_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert3_0 : Ix → Tree := ![
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 4,
.leaf 1,
.leaf 1,
.leaf 7,
.leaf 12,
.leaf 1,
.leaf 6,
.leaf 12,
.leaf 2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_0 : ∀ n : Ix, checkTree 3 0 n kval tval (cert3_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_1 : Ix → Tree := ![
.leaf 6,
.leaf 2,
.leaf 0,
.leaf 4,
.leaf 0,
.leaf 0,
.leaf 7,
.leaf 0,
.leaf 0,
.leaf 6,
.leaf 2,
.leaf 13]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_1 : ∀ n : Ix, checkTree 3 1 n kval tval (cert3_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_2 : Ix → Tree := ![
.leaf 6,
.leaf 0,
.leaf 1,
.leaf 5,
.leaf 0,
.leaf 0,
.leaf 7,
.leaf 1,
.leaf 13,
.leaf 6,
.leaf 0,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_2 : ∀ n : Ix, checkTree 3 2 n kval tval (cert3_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_3 : Ix → Tree := ![
.leaf 4,
.leaf 4,
.leaf 5,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_3 : ∀ n : Ix, checkTree 3 3 n kval tval (cert3_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_4 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 9,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 5,
.leaf 12,
.leaf 5,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_4 : ∀ n : Ix, checkTree 3 4 n kval tval (cert3_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_5 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 6,
.leaf 12,
.leaf 4,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 4]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_5 : ∀ n : Ix, checkTree 3 5 n kval tval (cert3_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_6 : Ix → Tree := ![
.leaf 7,
.leaf 7,
.leaf 7,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_6 : ∀ n : Ix, checkTree 3 6 n kval tval (cert3_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 12,
.leaf 12,
.leaf 8]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_7 : ∀ n : Ix, checkTree 3 7 n kval tval (cert3_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 11,
.leaf 6,
.leaf 12,
.leaf 6,
.leaf 7]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_8 : ∀ n : Ix, checkTree 3 8 n kval tval (cert3_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_9 : Ix → Tree := ![
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_9 : ∀ n : Ix, checkTree 3 9 n kval tval (cert3_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 8]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_10 : ∀ n : Ix, checkTree 3 10 n kval tval (cert3_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_11 : Ix → Tree := ![
.leaf 2,
.leaf 13,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 8,
.leaf 7,
.leaf 12,
.leaf 8,
.leaf 9]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid3_11 : ∀ n : Ix, checkTree 3 11 n kval tval (cert3_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases3 (m n : Ix) (u v : ℕ) : Case 3 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 3 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 0 n kval tval _ (valid3_0 n) u v)
  · change Case 3 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 1 n kval tval _ (valid3_1 n) u v)
  · change Case 3 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 2 n kval tval _ (valid3_2 n) u v)
  · change Case 3 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 3 n kval tval _ (valid3_3 n) u v)
  · change Case 3 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 4 n kval tval _ (valid3_4 n) u v)
  · change Case 3 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 5 n kval tval _ (valid3_5 n) u v)
  · change Case 3 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 6 n kval tval _ (valid3_6 n) u v)
  · change Case 3 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 7 n kval tval _ (valid3_7 n) u v)
  · change Case 3 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 8 n kval tval _ (valid3_8 n) u v)
  · change Case 3 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 9 n kval tval _ (valid3_9 n) u v)
  · change Case 3 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 10 n kval tval _ (valid3_10 n) u v)
  · change Case 3 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 11 n kval tval _ (valid3_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert4_0 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.split 2 (.split 1 (.leaf 7) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.split 1 (.leaf 13) (.leaf 6))))))) (.leaf 7),
.split 1 (.leaf 1) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))))))) (.split 1 (.leaf 10) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))))))))))) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 10))))) (.leaf 1)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 2) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 2) (.leaf 12))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 2) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 2) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 2) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 7)))) (.split 1 (.split 0 (.leaf 1) (.leaf 7)) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 2) (.leaf 12))))))))))) (.split 1 (.leaf 2) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 7)))))) (.leaf 2),
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_0 : ∀ n : Ix, checkTree 4 0 n kval tval (cert4_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_1 : Ix → Tree := ![
.leaf 12,
.split 2 (.split 2 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 6) (.leaf 12)))))))))) (.leaf 6)) (.leaf 0),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 0))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 0)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 0))) (.split 1 (.split 0 (.leaf 0) (.leaf 0)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 2 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12)) (.leaf 8)))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 0)))))) (.leaf 0),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4)))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4))) (.split 1 (.split 0 (.leaf 4) (.leaf 4)) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12)))))))))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 4)))))) (.leaf 4),
.split 2 (.split 1 (.leaf 5) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12)))))) (.leaf 0)))))) (.leaf 5),
.split 2 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 1 (.split 0 (.leaf 13) (.leaf 0)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 1 (.leaf 13) (.leaf 0))))))) (.leaf 0),
.split 2 (.split 1 (.leaf 9) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))))))) (.leaf 8)))))) (.leaf 9),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 2)))) (.split 1 (.split 0 (.leaf 0) (.leaf 2)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12))))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 2)))))) (.leaf 0),
.split 2 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 7) (.leaf 12))) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 7) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 7)))))) (.leaf 6)))))) (.leaf 6),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 0)))) (.split 1 (.split 0 (.leaf 0) (.leaf 0)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 0)))))) (.leaf 7)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_1 : ∀ n : Ix, checkTree 4 1 n kval tval (cert4_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_2 : Ix → Tree := ![
.leaf 12,
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 0))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 0)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 0))) (.split 1 (.split 0 (.leaf 0) (.leaf 0)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 2 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12)) (.leaf 8)))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 0)))))) (.leaf 0),
.split 2 (.split 2 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 2 (.split 1 (.leaf 10) (.leaf 12)) (.leaf 12)) (.leaf 10)))))))))) (.leaf 6)) (.leaf 0),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4)))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4))) (.split 1 (.split 0 (.leaf 4) (.leaf 4)) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12)))))))))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 4)))))) (.leaf 5),
.split 2 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 1 (.split 0 (.leaf 13) (.leaf 0)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 1 (.leaf 13) (.leaf 0))))))) (.leaf 0),
.split 2 (.split 1 (.leaf 4) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))) (.leaf 0)))))) (.leaf 4),
.split 2 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.leaf 12))) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 1 (.leaf 10) (.leaf 12)))))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 10)))))) (.leaf 8)))))) (.leaf 8),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 0)))))) (.leaf 7),
.split 2 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.leaf 6)))))) (.leaf 6),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 1) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))))))) (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 1)))))) (.leaf 0)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_2 : ∀ n : Ix, checkTree 4 2 n kval tval (cert4_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_3 : Ix → Tree := ![
.split 2 (.split 1 (.leaf 7) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.split 1 (.leaf 13) (.leaf 6))))))) (.leaf 7),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4)))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4))) (.split 1 (.split 0 (.leaf 4) (.leaf 4)) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12)))))))))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 4)))))) (.leaf 4),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4)))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 4))) (.split 1 (.split 0 (.leaf 4) (.leaf 4)) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12)))))))))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 4)))))) (.leaf 5),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_3 : ∀ n : Ix, checkTree 4 3 n kval tval (cert4_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_4 : Ix → Tree := ![
.split 1 (.leaf 1) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))))))) (.split 1 (.leaf 10) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))))))))))) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 10))))) (.leaf 1)),
.split 2 (.split 1 (.leaf 5) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12)))))) (.leaf 0)))))) (.leaf 5),
.split 2 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 1 (.split 0 (.leaf 13) (.leaf 0)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 1 (.leaf 13) (.leaf 0))))))) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))))))) (.leaf 7)) (.leaf 7),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 3))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 3))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 3))))))) (.leaf 8),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 1 (.leaf 10) (.split 1 (.leaf 9) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.leaf 12))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.leaf 12)))))) (.leaf 8))))))) (.leaf 10),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5))) (.split 1 (.split 0 (.leaf 3) (.leaf 5)) (.split 1 (.leaf 5) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 5)))))) (.leaf 5),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))))) (.leaf 6))))))) (.leaf 6),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5))) (.split 1 (.split 0 (.leaf 3) (.leaf 5)) (.split 1 (.leaf 5) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 5)))))) (.leaf 7)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_4 : ∀ n : Ix, checkTree 4 4 n kval tval (cert4_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_5 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 2) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 2) (.leaf 12))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 2) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 2) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 2) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 7)))) (.split 1 (.split 0 (.leaf 1) (.leaf 7)) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 2) (.leaf 12))))))))))) (.split 1 (.leaf 2) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 7)))))) (.leaf 2),
.split 2 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 1 (.split 0 (.leaf 13) (.leaf 0)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 1 (.leaf 13) (.leaf 0))))))) (.leaf 0),
.split 2 (.split 1 (.leaf 4) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 2 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))) (.leaf 0)))))) (.leaf 4),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 3))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 3))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 3))))))) (.leaf 8),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))))))) (.leaf 7)) (.leaf 10),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.leaf 8))))))) (.leaf 8),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4))) (.split 1 (.split 0 (.leaf 3) (.leaf 4)) (.split 1 (.leaf 4) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 4)))))) (.leaf 10),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 1 (.leaf 7) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))))) (.leaf 6))))))) (.leaf 7),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4))) (.split 1 (.split 0 (.leaf 3) (.leaf 4)) (.split 1 (.leaf 4) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 4)))))) (.leaf 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_5 : ∀ n : Ix, checkTree 4 5 n kval tval (cert4_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_6 : Ix → Tree := ![
.leaf 12,
.split 2 (.split 1 (.leaf 9) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12))))))) (.leaf 8)))))) (.leaf 9),
.split 2 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.leaf 12))) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 1 (.leaf 10) (.leaf 12)))))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 10)))))) (.leaf 8)))))) (.leaf 8),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)) (.leaf 12),
.leaf 12,
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)) (.leaf 12),
.leaf 12,
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_6 : ∀ n : Ix, checkTree 4 6 n kval tval (cert4_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_7 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 1 (.leaf 10) (.split 1 (.leaf 9) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.leaf 12))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 9) (.leaf 12)))))) (.leaf 8))))))) (.leaf 10),
.split 2 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.leaf 8))))))) (.leaf 8),
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_7 : ∀ n : Ix, checkTree 4 7 n kval tval (cert4_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_8 : Ix → Tree := ![
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 2)))) (.split 1 (.split 0 (.leaf 0) (.leaf 2)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 2) (.leaf 12))))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 2)))))) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 0)))))) (.leaf 7),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5))) (.split 1 (.split 0 (.leaf 3) (.leaf 5)) (.split 1 (.leaf 5) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 5)))))) (.leaf 5),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4))) (.split 1 (.split 0 (.leaf 3) (.leaf 4)) (.split 1 (.leaf 4) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 4)))))) (.leaf 10),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.leaf 12,
.split 2 (.split 1 (.leaf 11) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.leaf 7)))))) (.leaf 11),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.leaf 12,
.split 2 (.split 1 (.leaf 7) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.split 1 (.leaf 13) (.leaf 6))))))) (.leaf 7)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_8 : ∀ n : Ix, checkTree 4 8 n kval tval (cert4_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_9 : Ix → Tree := ![
.leaf 12,
.split 2 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 7) (.leaf 12))) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 7) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 7)))))) (.leaf 6)))))) (.leaf 6),
.split 2 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.leaf 6)))))) (.leaf 6),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)) (.leaf 12),
.leaf 12,
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)) (.leaf 12),
.leaf 12,
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_9 : ∀ n : Ix, checkTree 4 9 n kval tval (cert4_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_10 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))))) (.leaf 6))))))) (.leaf 6),
.split 2 (.split 1 (.leaf 7) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))))) (.leaf 6))))))) (.leaf 7),
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_10 : ∀ n : Ix, checkTree 4 10 n kval tval (cert4_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert4_11 : Ix → Tree := ![
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 0)))) (.split 1 (.split 0 (.leaf 0) (.leaf 0)) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 0)))))) (.leaf 7),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 1) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))))))) (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 1) (.leaf 12)))))))))))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 1)))))) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12)))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))))))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))))))))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 5))) (.split 1 (.split 0 (.leaf 3) (.leaf 5)) (.split 1 (.leaf 5) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 5)))))) (.leaf 7),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 4))) (.split 1 (.split 0 (.leaf 3) (.leaf 4)) (.split 1 (.leaf 4) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))))))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 4)))))) (.leaf 4),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.leaf 12,
.split 2 (.split 1 (.leaf 7) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.split 1 (.leaf 13) (.leaf 6))))))) (.leaf 7),
.split 2 (.split 2 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))))))))) (.leaf 12)) (.leaf 12),
.leaf 12,
.split 2 (.split 1 (.leaf 8) (.split 1 (.leaf 7) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 8) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 8) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 8) (.leaf 12))))))) (.leaf 7)))))) (.leaf 8)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid4_11 : ∀ n : Ix, checkTree 4 11 n kval tval (cert4_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases4 (m n : Ix) (u v : ℕ) : Case 4 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 4 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 0 n kval tval _ (valid4_0 n) u v)
  · change Case 4 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 1 n kval tval _ (valid4_1 n) u v)
  · change Case 4 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 2 n kval tval _ (valid4_2 n) u v)
  · change Case 4 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 3 n kval tval _ (valid4_3 n) u v)
  · change Case 4 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 4 n kval tval _ (valid4_4 n) u v)
  · change Case 4 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 5 n kval tval _ (valid4_5 n) u v)
  · change Case 4 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 6 n kval tval _ (valid4_6 n) u v)
  · change Case 4 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 7 n kval tval _ (valid4_7 n) u v)
  · change Case 4 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 8 n kval tval _ (valid4_8 n) u v)
  · change Case 4 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 9 n kval tval _ (valid4_9 n) u v)
  · change Case 4 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 10 n kval tval _ (valid4_10 n) u v)
  · change Case 4 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 4 11 n kval tval _ (valid4_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert5_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 13,
.leaf 1,
.leaf 1,
.leaf 7,
.leaf 12,
.leaf 1,
.leaf 10,
.leaf 12,
.leaf 2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_0 : ∀ n : Ix, checkTree 5 0 n kval tval (cert5_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 4,
.leaf 12,
.leaf 0,
.leaf 13,
.leaf 0,
.leaf 0,
.leaf 11,
.leaf 2,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_1 : ∀ n : Ix, checkTree 5 1 n kval tval (cert5_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 5,
.leaf 0,
.leaf 1,
.leaf 8,
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 0,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_2 : ∀ n : Ix, checkTree 5 2 n kval tval (cert5_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_3 : Ix → Tree := ![
.leaf 13,
.leaf 4,
.leaf 5,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_3 : ∀ n : Ix, checkTree 5 3 n kval tval (cert5_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 5,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_4 : ∀ n : Ix, checkTree 5 4 n kval tval (cert5_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_5 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_5 : ∀ n : Ix, checkTree 5 5 n kval tval (cert5_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_6 : Ix → Tree := ![
.leaf 7,
.leaf 13,
.leaf 8,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_6 : ∀ n : Ix, checkTree 5 6 n kval tval (cert5_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 8]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_7 : ∀ n : Ix, checkTree 5 7 n kval tval (cert5_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 6,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_8 : ∀ n : Ix, checkTree 5 8 n kval tval (cert5_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_9 : Ix → Tree := ![
.leaf 10,
.leaf 11,
.leaf 13,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_9 : ∀ n : Ix, checkTree 5 9 n kval tval (cert5_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 13]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_10 : ∀ n : Ix, checkTree 5 10 n kval tval (cert5_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 8,
.leaf 6,
.leaf 12,
.leaf 13,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid5_11 : ∀ n : Ix, checkTree 5 11 n kval tval (cert5_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases5 (m n : Ix) (u v : ℕ) : Case 5 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 5 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 0 n kval tval _ (valid5_0 n) u v)
  · change Case 5 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 1 n kval tval _ (valid5_1 n) u v)
  · change Case 5 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 2 n kval tval _ (valid5_2 n) u v)
  · change Case 5 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 3 n kval tval _ (valid5_3 n) u v)
  · change Case 5 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 4 n kval tval _ (valid5_4 n) u v)
  · change Case 5 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 5 n kval tval _ (valid5_5 n) u v)
  · change Case 5 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 6 n kval tval _ (valid5_6 n) u v)
  · change Case 5 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 7 n kval tval _ (valid5_7 n) u v)
  · change Case 5 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 8 n kval tval _ (valid5_8 n) u v)
  · change Case 5 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 9 n kval tval _ (valid5_9 n) u v)
  · change Case 5 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 10 n kval tval _ (valid5_10 n) u v)
  · change Case 5 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 11 n kval tval _ (valid5_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert6_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 6,
.leaf 9,
.leaf 1,
.leaf 2,
.leaf 7,
.leaf 12,
.leaf 1,
.leaf 6,
.leaf 12,
.leaf 2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_0 : ∀ n : Ix, checkTree 6 0 n kval tval (cert6_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 4,
.leaf 12,
.leaf 0,
.leaf 13,
.leaf 0,
.leaf 0,
.leaf 11,
.leaf 2,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_1 : ∀ n : Ix, checkTree 6 1 n kval tval (cert6_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_2 : Ix → Tree := ![
.leaf 6,
.leaf 0,
.leaf 0,
.leaf 5,
.leaf 0,
.leaf 1,
.leaf 8,
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 0,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_2 : ∀ n : Ix, checkTree 6 2 n kval tval (cert6_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_3 : Ix → Tree := ![
.leaf 9,
.leaf 4,
.leaf 5,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_3 : ∀ n : Ix, checkTree 6 3 n kval tval (cert6_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_4 : ∀ n : Ix, checkTree 6 4 n kval tval (cert6_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_5 : Ix → Tree := ![
.leaf 2,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 9,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_5 : ∀ n : Ix, checkTree 6 5 n kval tval (cert6_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_6 : Ix → Tree := ![
.leaf 7,
.leaf 13,
.leaf 8,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_6 : ∀ n : Ix, checkTree 6 6 n kval tval (cert6_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_7 : ∀ n : Ix, checkTree 6 7 n kval tval (cert6_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 6,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_8 : ∀ n : Ix, checkTree 6 8 n kval tval (cert6_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_9 : Ix → Tree := ![
.leaf 6,
.leaf 11,
.leaf 13,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_9 : ∀ n : Ix, checkTree 6 9 n kval tval (cert6_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 9]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_10 : ∀ n : Ix, checkTree 6 10 n kval tval (cert6_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 9,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid6_11 : ∀ n : Ix, checkTree 6 11 n kval tval (cert6_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases6 (m n : Ix) (u v : ℕ) : Case 6 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 6 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 0 n kval tval _ (valid6_0 n) u v)
  · change Case 6 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 1 n kval tval _ (valid6_1 n) u v)
  · change Case 6 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 2 n kval tval _ (valid6_2 n) u v)
  · change Case 6 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 3 n kval tval _ (valid6_3 n) u v)
  · change Case 6 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 4 n kval tval _ (valid6_4 n) u v)
  · change Case 6 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 5 n kval tval _ (valid6_5 n) u v)
  · change Case 6 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 6 n kval tval _ (valid6_6 n) u v)
  · change Case 6 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 7 n kval tval _ (valid6_7 n) u v)
  · change Case 6 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 8 n kval tval _ (valid6_8 n) u v)
  · change Case 6 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 9 n kval tval _ (valid6_9 n) u v)
  · change Case 6 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 10 n kval tval _ (valid6_10 n) u v)
  · change Case 6 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 11 n kval tval _ (valid6_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert7_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 6,
.leaf 1,
.leaf 1,
.leaf 7,
.leaf 12,
.leaf 1,
.leaf 6,
.leaf 12,
.leaf 2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_0 : ∀ n : Ix, checkTree 7 0 n kval tval (cert7_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 4,
.leaf 12,
.leaf 0,
.leaf 9,
.leaf 0,
.leaf 0,
.leaf 11,
.leaf 2,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_1 : ∀ n : Ix, checkTree 7 1 n kval tval (cert7_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 5,
.leaf 0,
.leaf 0,
.leaf 8,
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 0,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_2 : ∀ n : Ix, checkTree 7 2 n kval tval (cert7_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_3 : Ix → Tree := ![
.leaf 6,
.leaf 4,
.leaf 5,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_3 : ∀ n : Ix, checkTree 7 3 n kval tval (cert7_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_4 : ∀ n : Ix, checkTree 7 4 n kval tval (cert7_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_5 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_5 : ∀ n : Ix, checkTree 7 5 n kval tval (cert7_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_6 : Ix → Tree := ![
.leaf 7,
.leaf 9,
.leaf 8,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_6 : ∀ n : Ix, checkTree 7 6 n kval tval (cert7_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_7 : ∀ n : Ix, checkTree 7 7 n kval tval (cert7_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 6,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_8 : ∀ n : Ix, checkTree 7 8 n kval tval (cert7_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_9 : Ix → Tree := ![
.leaf 6,
.leaf 11,
.leaf 13,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_9 : ∀ n : Ix, checkTree 7 9 n kval tval (cert7_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 9]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_10 : ∀ n : Ix, checkTree 7 10 n kval tval (cert7_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 9,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid7_11 : ∀ n : Ix, checkTree 7 11 n kval tval (cert7_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases7 (m n : Ix) (u v : ℕ) : Case 7 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 7 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 0 n kval tval _ (valid7_0 n) u v)
  · change Case 7 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 1 n kval tval _ (valid7_1 n) u v)
  · change Case 7 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 2 n kval tval _ (valid7_2 n) u v)
  · change Case 7 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 3 n kval tval _ (valid7_3 n) u v)
  · change Case 7 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 4 n kval tval _ (valid7_4 n) u v)
  · change Case 7 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 5 n kval tval _ (valid7_5 n) u v)
  · change Case 7 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 6 n kval tval _ (valid7_6 n) u v)
  · change Case 7 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 7 n kval tval _ (valid7_7 n) u v)
  · change Case 7 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 8 n kval tval _ (valid7_8 n) u v)
  · change Case 7 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 9 n kval tval _ (valid7_9 n) u v)
  · change Case 7 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 10 n kval tval _ (valid7_10 n) u v)
  · change Case 7 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 11 n kval tval _ (valid7_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert8_0 : Ix → Tree := ![
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12)))) (.leaf 2)) (.leaf 9),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 11) (.leaf 8)) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.leaf 8)) (.split 1 (.leaf 11) (.leaf 1)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 11) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12)))) (.leaf 2)) (.split 1 (.leaf 11) (.leaf 2)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12)))) (.leaf 2)) (.leaf 3),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.leaf 8)) (.split 1 (.split 0 (.leaf 2) (.leaf 8)) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 2) (.leaf 8)) (.leaf 8))) (.split 1 (.leaf 2) (.leaf 2)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))) (.leaf 1)) (.leaf 1),
.leaf 12,
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))))) (.leaf 1),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 10) (.leaf 2))) (.split 1 (.leaf 1) (.leaf 10)),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.leaf 2)) (.leaf 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_0 : ∀ n : Ix, checkTree 8 0 n kval tval (cert8_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_1 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12)))) (.leaf 2)) (.leaf 9),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 1 (.leaf 12) (.leaf 12)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 10) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 9) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.leaf 10),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.leaf 0)) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 1 (.leaf 12) (.leaf 12)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 10) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12)))) (.leaf 7)) (.leaf 10),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))) (.leaf 6)) (.leaf 0),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 10))))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 10)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 10))) (.split 1 (.split 0 (.leaf 0) (.leaf 10)) (.split 1 (.leaf 10) (.leaf 12)))))) (.split 1 (.leaf 2) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 10)))))) (.leaf 2),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.leaf 0)) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.leaf 2)) (.leaf 2),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_1 : ∀ n : Ix, checkTree 8 1 n kval tval (cert8_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_2 : Ix → Tree := ![
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 11) (.leaf 8)) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.leaf 8)) (.split 1 (.leaf 11) (.leaf 1)),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 10) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 9) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.leaf 10),
.split 2 (.split 1 (.leaf 9) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))) (.leaf 9),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.leaf 8)) (.split 1 (.split 0 (.leaf 0) (.leaf 8)) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 8)) (.leaf 8))) (.split 1 (.leaf 0) (.leaf 0)),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.leaf 0),
.split 2 (.split 1 (.split 0 (.leaf 1) (.leaf 1)) (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 1 (.leaf 1) (.leaf 1)),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.leaf 1),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))))) (.leaf 1),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.split 1 (.leaf 0) (.leaf 0)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 10) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12)))) (.split 0 (.split 1 (.leaf 10) (.leaf 7)) (.leaf 7))) (.split 1 (.leaf 13) (.leaf 10)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))) (.leaf 6)) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.leaf 0)) (.split 1 (.leaf 0) (.leaf 12)))) (.split 1 (.leaf 1) (.leaf 0))) (.leaf 1)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_2 : ∀ n : Ix, checkTree 8 2 n kval tval (cert8_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_3 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 11) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12)))) (.leaf 2)) (.split 1 (.leaf 11) (.leaf 2)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.leaf 0)) (.leaf 0),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.leaf 8)) (.split 1 (.split 0 (.leaf 0) (.leaf 8)) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 8)) (.leaf 8))) (.split 1 (.leaf 0) (.leaf 0)),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 5) (.leaf 12))) (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 5) (.leaf 12))) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12)))) (.leaf 5)) (.leaf 9),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 11) (.leaf 8)) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.leaf 8)) (.split 1 (.leaf 11) (.leaf 4)),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12)))) (.leaf 4)) (.leaf 4),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12)))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12))))))) (.leaf 4),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12))) (.split 0 (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12))) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 9) (.leaf 5))) (.split 1 (.leaf 4) (.leaf 9)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.leaf 5)) (.leaf 5)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_3 : ∀ n : Ix, checkTree 8 3 n kval tval (cert8_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_4 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12)))) (.leaf 2)) (.leaf 3),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 1 (.leaf 12) (.leaf 12)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 5) (.leaf 12))) (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 5) (.leaf 12))) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12)))) (.leaf 5)) (.leaf 9),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 1 (.leaf 12) (.leaf 12)))))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))) (.leaf 9),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 5) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12)))) (.leaf 7)) (.leaf 3),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))) (.leaf 6)) (.leaf 9),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 9))))) (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 9)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 9))) (.split 1 (.split 0 (.leaf 3) (.leaf 9)) (.split 1 (.leaf 9) (.leaf 12)))))) (.split 1 (.leaf 5) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 9)))))) (.leaf 5),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.leaf 5)) (.leaf 5),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.leaf 3)) (.leaf 3),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_4 : ∀ n : Ix, checkTree 8 4 n kval tval (cert8_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_5 : Ix → Tree := ![
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.leaf 8)) (.split 1 (.split 0 (.leaf 2) (.leaf 8)) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 2) (.leaf 8)) (.leaf 8))) (.split 1 (.leaf 2) (.leaf 2)),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.leaf 0),
.split 2 (.split 1 (.split 0 (.leaf 1) (.leaf 1)) (.split 1 (.leaf 1) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))))) (.split 1 (.leaf 1) (.leaf 1)),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 11) (.leaf 8)) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))))) (.leaf 8)) (.split 1 (.leaf 11) (.leaf 4)),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 9) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))) (.leaf 9),
.split 2 (.split 1 (.leaf 10) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))))) (.leaf 10),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12)))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12))))))) (.leaf 4),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))) (.leaf 4),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))) (.split 1 (.leaf 3) (.leaf 3)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12)))) (.leaf 7)) (.leaf 3),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.leaf 6)) (.leaf 6))) (.split 1 (.leaf 13) (.leaf 9)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 4) (.leaf 3)) (.split 1 (.leaf 3) (.leaf 12)))) (.split 1 (.leaf 4) (.leaf 3))) (.leaf 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_5 : ∀ n : Ix, checkTree 8 5 n kval tval (cert8_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_6 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12)))) (.leaf 1)) (.leaf 1),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 10) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12)))) (.leaf 7)) (.leaf 10),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.leaf 1),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 5) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12)))) (.leaf 7)) (.leaf 3),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12)))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12))))))) (.leaf 4),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 8) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 13) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 13) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 0 (.split 1 (.leaf 13) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.split 0 (.leaf 13) (.leaf 12))))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 13) (.leaf 12))) (.leaf 12)))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 13) (.leaf 12))))))) (.leaf 9),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 10) (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.leaf 10))))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.leaf 10)))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.leaf 10))) (.split 1 (.split 0 (.leaf 7) (.leaf 10)) (.split 1 (.leaf 10) (.leaf 12)))))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 10)))))) (.leaf 10),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 11) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.leaf 12))) (.leaf 12))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))) (.leaf 11)) (.leaf 11),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12))) (.split 0 (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12))) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.split 1 (.leaf 7) (.leaf 12)))))) (.leaf 7)) (.leaf 7)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_6 : ∀ n : Ix, checkTree 8 6 n kval tval (cert8_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_7 : Ix → Tree := ![
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 2) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))) (.leaf 6)) (.leaf 0),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))))) (.leaf 1),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12)))) (.leaf 4)) (.leaf 4),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))) (.leaf 6)) (.leaf 9),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12)))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))) (.leaf 4),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 8) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 13) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 13) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.split 0 (.split 1 (.leaf 13) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.split 0 (.leaf 13) (.leaf 12))))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 13) (.leaf 12))) (.leaf 12)))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.split 1 (.leaf 13) (.leaf 12))))))) (.leaf 9),
.leaf 12,
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 9))))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 9)))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 9))) (.split 1 (.split 0 (.leaf 6) (.leaf 9)) (.split 1 (.leaf 9) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 9)))))) (.leaf 9),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 11) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.leaf 12))) (.leaf 12))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))) (.leaf 11)) (.leaf 11),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 6)) (.leaf 6)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_7 : ∀ n : Ix, checkTree 8 7 n kval tval (cert8_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_8 : Ix → Tree := ![
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 1) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))))))) (.leaf 1),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 10))))) (.split 1 (.split 0 (.leaf 2) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 10)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 10))) (.split 1 (.split 0 (.leaf 0) (.leaf 10)) (.split 1 (.leaf 10) (.leaf 12)))))) (.split 1 (.leaf 2) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 10)))))) (.leaf 2),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12)))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))))))) (.split 1 (.leaf 0) (.leaf 0)),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12)))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 4) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12))))))) (.leaf 4),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 9))))) (.split 1 (.split 0 (.leaf 5) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 9)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 9))) (.split 1 (.split 0 (.leaf 3) (.leaf 9)) (.split 1 (.leaf 9) (.leaf 12)))))) (.split 1 (.leaf 5) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 9)))))) (.leaf 5),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12)))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))))))) (.split 1 (.leaf 3) (.leaf 3)),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 10) (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.leaf 10))))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.leaf 10)))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 7) (.leaf 10))) (.split 1 (.split 0 (.leaf 7) (.leaf 10)) (.split 1 (.leaf 10) (.leaf 12)))))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 10)))))) (.leaf 10),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 9))))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 9)))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 9))) (.split 1 (.split 0 (.leaf 6) (.leaf 9)) (.split 1 (.leaf 9) (.leaf 12)))))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 9)))))) (.leaf 9),
.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 9)) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12)))))) (.leaf 9)) (.leaf 11),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.leaf 6),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.leaf 7),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 13) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 9) (.leaf 6)) (.split 1 (.leaf 6) (.leaf 12)))) (.split 1 (.split 0 (.leaf 13) (.leaf 9)) (.leaf 6))) (.split 1 (.leaf 13) (.split 1 (.leaf 13) (.leaf 9)))]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_8 : ∀ n : Ix, checkTree 8 8 n kval tval (cert8_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_9 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.split 1 (.leaf 1) (.leaf 12))) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.split 0 (.split 1 (.leaf 1) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 10) (.leaf 2))) (.split 1 (.leaf 1) (.leaf 10)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.split 1 (.leaf 0) (.leaf 12))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.leaf 0)) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 10) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12)))) (.split 0 (.split 1 (.leaf 10) (.leaf 7)) (.leaf 7))) (.split 1 (.leaf 13) (.leaf 10)),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.leaf 5)) (.leaf 5),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12)))) (.leaf 7)) (.leaf 3),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 11) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.leaf 12))) (.leaf 12))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))) (.leaf 11)) (.leaf 11),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.leaf 6),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 11) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 6)) (.split 1 (.leaf 11) (.leaf 6)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12)))) (.leaf 10)) (.leaf 10)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_9 : ∀ n : Ix, checkTree 8 9 n kval tval (cert8_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_10 : Ix → Tree := ![
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.leaf 2)) (.leaf 2),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))) (.leaf 6)) (.leaf 0),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12))) (.split 0 (.split 1 (.leaf 4) (.split 1 (.leaf 4) (.leaf 12))) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.split 0 (.split 1 (.leaf 4) (.leaf 12)) (.leaf 12)))))) (.split 1 (.leaf 9) (.leaf 5))) (.split 1 (.leaf 4) (.leaf 9)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.split 1 (.leaf 3) (.leaf 12))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.leaf 3)) (.leaf 3),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 9) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12)))) (.split 0 (.split 1 (.leaf 9) (.leaf 6)) (.leaf 6))) (.split 1 (.leaf 13) (.leaf 9)),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 11) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 8) (.split 0 (.leaf 8) (.leaf 12))) (.leaf 12))) (.split 1 (.leaf 8) (.split 1 (.leaf 8) (.leaf 12)))) (.leaf 11)) (.leaf 11),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 7) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))))) (.split 1 (.split 0 (.leaf 6) (.split 0 (.leaf 6) (.leaf 12))) (.leaf 12)))) (.split 1 (.leaf 7) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))))))) (.leaf 7),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 11) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 6)) (.split 1 (.leaf 11) (.leaf 6)),
.leaf 12,
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12)))) (.leaf 9)) (.leaf 9)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_10 : ∀ n : Ix, checkTree 8 10 n kval tval (cert8_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert8_11 : Ix → Tree := ![
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.split 1 (.split 0 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.split 1 (.leaf 2) (.leaf 12))) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.split 0 (.split 1 (.leaf 2) (.leaf 12)) (.leaf 12)))))) (.leaf 2)) (.leaf 2),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.split 0 (.leaf 0) (.leaf 12))) (.split 1 (.split 0 (.leaf 1) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.split 1 (.split 0 (.leaf 0) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.split 0 (.split 1 (.leaf 0) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 1) (.leaf 0)) (.split 1 (.leaf 0) (.leaf 12)))) (.split 1 (.leaf 1) (.leaf 0))) (.leaf 1),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.split 1 (.split 0 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.split 1 (.leaf 5) (.leaf 12))) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.split 0 (.split 1 (.leaf 5) (.leaf 12)) (.leaf 12)))))) (.leaf 5)) (.leaf 5),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12)))) (.leaf 12)) (.leaf 12),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.split 0 (.leaf 3) (.leaf 12))) (.split 1 (.split 0 (.leaf 4) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.split 1 (.split 0 (.leaf 3) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.split 0 (.split 1 (.leaf 3) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 4) (.leaf 3)) (.split 1 (.leaf 3) (.leaf 12)))) (.split 1 (.leaf 4) (.leaf 3))) (.leaf 4),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 7) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12))) (.split 0 (.split 1 (.leaf 7) (.split 1 (.leaf 7) (.leaf 12))) (.split 0 (.split 1 (.leaf 7) (.leaf 12)) (.split 1 (.leaf 7) (.leaf 12)))))) (.leaf 7)) (.leaf 7),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.split 1 (.leaf 6) (.leaf 12))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.leaf 6)) (.leaf 6),
.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 13) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 13) (.split 0 (.leaf 6) (.leaf 12))) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.split 1 (.split 0 (.leaf 6) (.leaf 12)) (.leaf 12)))))) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.split 0 (.split 1 (.leaf 6) (.leaf 12)) (.leaf 12)))) (.split 1 (.split 0 (.leaf 9) (.leaf 6)) (.split 1 (.leaf 6) (.leaf 12)))) (.split 1 (.split 0 (.leaf 13) (.leaf 9)) (.leaf 6))) (.split 1 (.leaf 13) (.split 1 (.leaf 13) (.leaf 9))),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.split 1 (.split 0 (.leaf 10) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.split 0 (.split 1 (.leaf 10) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 10) (.split 1 (.leaf 10) (.leaf 12)))) (.leaf 10)) (.leaf 10),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.split 1 (.split 0 (.leaf 9) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.split 0 (.split 1 (.leaf 9) (.leaf 12)) (.leaf 12)))) (.split 1 (.leaf 9) (.split 1 (.leaf 9) (.leaf 12)))) (.leaf 9)) (.leaf 9),
.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.split 1 (.split 0 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12))) (.split 1 (.split 0 (.leaf 12) (.split 0 (.leaf 12) (.leaf 12))) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.split 1 (.leaf 12) (.leaf 12))) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.split 0 (.split 1 (.leaf 12) (.leaf 12)) (.leaf 12)))))) (.leaf 12)) (.leaf 12)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid8_11 : ∀ n : Ix, checkTree 8 11 n kval tval (cert8_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases8 (m n : Ix) (u v : ℕ) : Case 8 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 8 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 0 n kval tval _ (valid8_0 n) u v)
  · change Case 8 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 1 n kval tval _ (valid8_1 n) u v)
  · change Case 8 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 2 n kval tval _ (valid8_2 n) u v)
  · change Case 8 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 3 n kval tval _ (valid8_3 n) u v)
  · change Case 8 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 4 n kval tval _ (valid8_4 n) u v)
  · change Case 8 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 5 n kval tval _ (valid8_5 n) u v)
  · change Case 8 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 6 n kval tval _ (valid8_6 n) u v)
  · change Case 8 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 7 n kval tval _ (valid8_7 n) u v)
  · change Case 8 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 8 n kval tval _ (valid8_8 n) u v)
  · change Case 8 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 9 n kval tval _ (valid8_9 n) u v)
  · change Case 8 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 10 n kval tval _ (valid8_10 n) u v)
  · change Case 8 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 8 11 n kval tval _ (valid8_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert9_0 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 1,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_0 : ∀ n : Ix, checkTree 9 0 n kval tval (cert9_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_1 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 12,
.leaf 2,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_1 : ∀ n : Ix, checkTree 9 1 n kval tval (cert9_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_2 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 0,
.leaf 4,
.leaf 12,
.leaf 0,
.leaf 7,
.leaf 12,
.leaf 0,
.leaf 10,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_2 : ∀ n : Ix, checkTree 9 2 n kval tval (cert9_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_3 : Ix → Tree := ![
.leaf 9,
.leaf 12,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_3 : ∀ n : Ix, checkTree 9 3 n kval tval (cert9_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_4 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 5,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_4 : ∀ n : Ix, checkTree 9 4 n kval tval (cert9_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_5 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 3,
.leaf 12,
.leaf 9,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_5 : ∀ n : Ix, checkTree 9 5 n kval tval (cert9_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_6 : Ix → Tree := ![
.leaf 12,
.leaf 11,
.leaf 7,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_6 : ∀ n : Ix, checkTree 9 6 n kval tval (cert9_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_7 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_7 : ∀ n : Ix, checkTree 9 7 n kval tval (cert9_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_8 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 13]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_8 : ∀ n : Ix, checkTree 9 8 n kval tval (cert9_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_9 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 10,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_9 : ∀ n : Ix, checkTree 9 9 n kval tval (cert9_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_10 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_10 : ∀ n : Ix, checkTree 9 10 n kval tval (cert9_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_11 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 13,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid9_11 : ∀ n : Ix, checkTree 9 11 n kval tval (cert9_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases9 (m n : Ix) (u v : ℕ) : Case 9 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 9 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 0 n kval tval _ (valid9_0 n) u v)
  · change Case 9 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 1 n kval tval _ (valid9_1 n) u v)
  · change Case 9 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 2 n kval tval _ (valid9_2 n) u v)
  · change Case 9 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 3 n kval tval _ (valid9_3 n) u v)
  · change Case 9 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 4 n kval tval _ (valid9_4 n) u v)
  · change Case 9 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 5 n kval tval _ (valid9_5 n) u v)
  · change Case 9 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 6 n kval tval _ (valid9_6 n) u v)
  · change Case 9 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 7 n kval tval _ (valid9_7 n) u v)
  · change Case 9 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 8 n kval tval _ (valid9_8 n) u v)
  · change Case 9 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 9 n kval tval _ (valid9_9 n) u v)
  · change Case 9 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 10 n kval tval _ (valid9_10 n) u v)
  · change Case 9 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 11 n kval tval _ (valid9_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert10_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 1,
.leaf 2,
.leaf 12,
.leaf 2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_0 : ∀ n : Ix, checkTree 10 0 n kval tval (cert10_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 2,
.leaf 2,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_1 : ∀ n : Ix, checkTree 10 1 n kval tval (cert10_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 1,
.leaf 0,
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_2 : ∀ n : Ix, checkTree 10 2 n kval tval (cert10_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_3 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 4,
.leaf 12,
.leaf 5,
.leaf 5]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_3 : ∀ n : Ix, checkTree 10 3 n kval tval (cert10_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 5,
.leaf 5,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_4 : ∀ n : Ix, checkTree 10 4 n kval tval (cert10_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_5 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 1,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_5 : ∀ n : Ix, checkTree 10 5 n kval tval (cert10_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_6 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 8,
.leaf 7,
.leaf 12,
.leaf 8,
.leaf 8]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_6 : ∀ n : Ix, checkTree 10 6 n kval tval (cert10_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 8,
.leaf 12,
.leaf 6,
.leaf 8,
.leaf 12,
.leaf 8]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_7 : ∀ n : Ix, checkTree 10 7 n kval tval (cert10_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 7,
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_8 : ∀ n : Ix, checkTree 10 8 n kval tval (cert10_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_9 : Ix → Tree := ![
.leaf 2,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 8,
.leaf 6,
.leaf 12,
.leaf 13,
.leaf 13]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_9 : ∀ n : Ix, checkTree 10 9 n kval tval (cert10_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 5,
.leaf 5,
.leaf 3,
.leaf 8,
.leaf 12,
.leaf 6,
.leaf 13,
.leaf 12,
.leaf 13]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_10 : ∀ n : Ix, checkTree 10 10 n kval tval (cert10_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 8,
.leaf 8,
.leaf 6,
.leaf 13,
.leaf 13,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid10_11 : ∀ n : Ix, checkTree 10 11 n kval tval (cert10_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases10 (m n : Ix) (u v : ℕ) : Case 10 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 10 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 0 n kval tval _ (valid10_0 n) u v)
  · change Case 10 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 1 n kval tval _ (valid10_1 n) u v)
  · change Case 10 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 2 n kval tval _ (valid10_2 n) u v)
  · change Case 10 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 3 n kval tval _ (valid10_3 n) u v)
  · change Case 10 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 4 n kval tval _ (valid10_4 n) u v)
  · change Case 10 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 5 n kval tval _ (valid10_5 n) u v)
  · change Case 10 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 6 n kval tval _ (valid10_6 n) u v)
  · change Case 10 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 7 n kval tval _ (valid10_7 n) u v)
  · change Case 10 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 8 n kval tval _ (valid10_8 n) u v)
  · change Case 10 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 9 n kval tval _ (valid10_9 n) u v)
  · change Case 10 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 10 n kval tval _ (valid10_10 n) u v)
  · change Case 10 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 11 n kval tval _ (valid10_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert11_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 2,
.leaf 1,
.leaf 2,
.leaf 1,
.leaf 12,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_0 : ∀ n : Ix, checkTree 11 0 n kval tval (cert11_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 2,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_1 : ∀ n : Ix, checkTree 11 1 n kval tval (cert11_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_2 : ∀ n : Ix, checkTree 11 2 n kval tval (cert11_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_3 : Ix → Tree := ![
.leaf 2,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 5]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_3 : ∀ n : Ix, checkTree 11 3 n kval tval (cert11_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 5,
.leaf 3,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_4 : ∀ n : Ix, checkTree 11 4 n kval tval (cert11_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_5 : Ix → Tree := ![
.leaf 2,
.leaf 0,
.leaf 0,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_5 : ∀ n : Ix, checkTree 11 5 n kval tval (cert11_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_6 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 8,
.leaf 7,
.leaf 12,
.leaf 8,
.leaf 7]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_6 : ∀ n : Ix, checkTree 11 6 n kval tval (cert11_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 8,
.leaf 12,
.leaf 6,
.leaf 8,
.leaf 12,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_7 : ∀ n : Ix, checkTree 11 7 n kval tval (cert11_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 7,
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_8 : ∀ n : Ix, checkTree 11 8 n kval tval (cert11_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_9 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 8,
.leaf 6,
.leaf 12,
.leaf 6,
.leaf 10]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_9 : ∀ n : Ix, checkTree 11 9 n kval tval (cert11_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 8,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 9]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_10 : ∀ n : Ix, checkTree 11 10 n kval tval (cert11_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 7,
.leaf 6,
.leaf 6,
.leaf 10,
.leaf 9,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid11_11 : ∀ n : Ix, checkTree 11 11 n kval tval (cert11_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases11 (m n : Ix) (u v : ℕ) : Case 11 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 11 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 0 n kval tval _ (valid11_0 n) u v)
  · change Case 11 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 1 n kval tval _ (valid11_1 n) u v)
  · change Case 11 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 2 n kval tval _ (valid11_2 n) u v)
  · change Case 11 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 3 n kval tval _ (valid11_3 n) u v)
  · change Case 11 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 4 n kval tval _ (valid11_4 n) u v)
  · change Case 11 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 5 n kval tval _ (valid11_5 n) u v)
  · change Case 11 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 6 n kval tval _ (valid11_6 n) u v)
  · change Case 11 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 7 n kval tval _ (valid11_7 n) u v)
  · change Case 11 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 8 n kval tval _ (valid11_8 n) u v)
  · change Case 11 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 9 n kval tval _ (valid11_9 n) u v)
  · change Case 11 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 10 n kval tval _ (valid11_10 n) u v)
  · change Case 11 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 11 n kval tval _ (valid11_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert12_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_0 : ∀ n : Ix, checkTree 12 0 n kval tval (cert12_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 2,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_1 : ∀ n : Ix, checkTree 12 1 n kval tval (cert12_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 1,
.leaf 0,
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_2 : ∀ n : Ix, checkTree 12 2 n kval tval (cert12_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_3 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 5]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_3 : ∀ n : Ix, checkTree 12 3 n kval tval (cert12_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 5,
.leaf 3,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_4 : ∀ n : Ix, checkTree 12 4 n kval tval (cert12_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_5 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 1,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_5 : ∀ n : Ix, checkTree 12 5 n kval tval (cert12_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_6 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 8,
.leaf 7,
.leaf 12,
.leaf 8,
.leaf 7]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_6 : ∀ n : Ix, checkTree 12 6 n kval tval (cert12_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 8,
.leaf 12,
.leaf 6,
.leaf 8,
.leaf 12,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_7 : ∀ n : Ix, checkTree 12 7 n kval tval (cert12_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 7,
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_8 : ∀ n : Ix, checkTree 12 8 n kval tval (cert12_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_9 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 8,
.leaf 6,
.leaf 12,
.leaf 6,
.leaf 10]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_9 : ∀ n : Ix, checkTree 12 9 n kval tval (cert12_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 8,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 9]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_10 : ∀ n : Ix, checkTree 12 10 n kval tval (cert12_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 7,
.leaf 6,
.leaf 6,
.leaf 10,
.leaf 9,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid12_11 : ∀ n : Ix, checkTree 12 11 n kval tval (cert12_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases12 (m n : Ix) (u v : ℕ) : Case 12 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 12 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 0 n kval tval _ (valid12_0 n) u v)
  · change Case 12 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 1 n kval tval _ (valid12_1 n) u v)
  · change Case 12 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 2 n kval tval _ (valid12_2 n) u v)
  · change Case 12 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 3 n kval tval _ (valid12_3 n) u v)
  · change Case 12 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 4 n kval tval _ (valid12_4 n) u v)
  · change Case 12 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 5 n kval tval _ (valid12_5 n) u v)
  · change Case 12 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 6 n kval tval _ (valid12_6 n) u v)
  · change Case 12 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 7 n kval tval _ (valid12_7 n) u v)
  · change Case 12 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 8 n kval tval _ (valid12_8 n) u v)
  · change Case 12 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 9 n kval tval _ (valid12_9 n) u v)
  · change Case 12 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 10 n kval tval _ (valid12_10 n) u v)
  · change Case 12 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 11 n kval tval _ (valid12_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert13_0 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_0 : ∀ n : Ix, checkTree 13 0 n kval tval (cert13_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_1 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 4,
.leaf 12,
.leaf 9,
.leaf 7,
.leaf 12,
.leaf 9,
.leaf 10,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_1 : ∀ n : Ix, checkTree 13 1 n kval tval (cert13_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_2 : Ix → Tree := ![
.leaf 12,
.leaf 9,
.leaf 0,
.leaf 4,
.leaf 9,
.leaf 0,
.leaf 7,
.leaf 12,
.leaf 0,
.leaf 10,
.leaf 12,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_2 : ∀ n : Ix, checkTree 13 2 n kval tval (cert13_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_3 : Ix → Tree := ![
.leaf 9,
.leaf 4,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_3 : ∀ n : Ix, checkTree 13 3 n kval tval (cert13_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 6,
.leaf 9,
.leaf 12,
.leaf 9,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_4 : ∀ n : Ix, checkTree 13 4 n kval tval (cert13_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_5 : Ix → Tree := ![
.leaf 1,
.leaf 9,
.leaf 0,
.leaf 12,
.leaf 9,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 3,
.leaf 12,
.leaf 9,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_5 : ∀ n : Ix, checkTree 13 5 n kval tval (cert13_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_6 : Ix → Tree := ![
.leaf 12,
.leaf 7,
.leaf 7,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_6 : ∀ n : Ix, checkTree 13 6 n kval tval (cert13_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_7 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_7 : ∀ n : Ix, checkTree 13 7 n kval tval (cert13_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_8 : Ix → Tree := ![
.leaf 12,
.leaf 9,
.leaf 0,
.leaf 12,
.leaf 9,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_8 : ∀ n : Ix, checkTree 13 8 n kval tval (cert13_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_9 : Ix → Tree := ![
.leaf 12,
.leaf 10,
.leaf 10,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_9 : ∀ n : Ix, checkTree 13 9 n kval tval (cert13_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_10 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 9,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_10 : ∀ n : Ix, checkTree 13 10 n kval tval (cert13_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_11 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid13_11 : ∀ n : Ix, checkTree 13 11 n kval tval (cert13_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases13 (m n : Ix) (u v : ℕ) : Case 13 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 13 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 0 n kval tval _ (valid13_0 n) u v)
  · change Case 13 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 1 n kval tval _ (valid13_1 n) u v)
  · change Case 13 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 2 n kval tval _ (valid13_2 n) u v)
  · change Case 13 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 3 n kval tval _ (valid13_3 n) u v)
  · change Case 13 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 4 n kval tval _ (valid13_4 n) u v)
  · change Case 13 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 5 n kval tval _ (valid13_5 n) u v)
  · change Case 13 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 6 n kval tval _ (valid13_6 n) u v)
  · change Case 13 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 7 n kval tval _ (valid13_7 n) u v)
  · change Case 13 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 8 n kval tval _ (valid13_8 n) u v)
  · change Case 13 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 9 n kval tval _ (valid13_9 n) u v)
  · change Case 13 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 10 n kval tval _ (valid13_10 n) u v)
  · change Case 13 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 11 n kval tval _ (valid13_11 n) u v)
end PebbleH4

namespace PebbleH4
def cert14_0 : Ix → Tree := ![
.leaf 2,
.leaf 2,
.leaf 1,
.leaf 5,
.leaf 1,
.leaf 1,
.leaf 4,
.leaf 1,
.leaf 13,
.leaf 4,
.leaf 1,
.leaf 2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_0 : ∀ n : Ix, checkTree 14 0 n kval tval (cert14_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_1 : Ix → Tree := ![
.leaf 2,
.leaf 2,
.leaf 0,
.leaf 4,
.leaf 0,
.leaf 13,
.leaf 3,
.leaf 0,
.leaf 0,
.leaf 3,
.leaf 2,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_1 : ∀ n : Ix, checkTree 14 1 n kval tval (cert14_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 4,
.leaf 13,
.leaf 0,
.leaf 3,
.leaf 13,
.leaf 0,
.leaf 3,
.leaf 0,
.leaf 0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_2 : ∀ n : Ix, checkTree 14 2 n kval tval (cert14_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_3 : Ix → Tree := ![
.leaf 5,
.leaf 4,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_3 : ∀ n : Ix, checkTree 14 3 n kval tval (cert14_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_4 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_4 : ∀ n : Ix, checkTree 14 4 n kval tval (cert14_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_5 : Ix → Tree := ![
.leaf 1,
.leaf 13,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 3,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_5 : ∀ n : Ix, checkTree 14 5 n kval tval (cert14_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_6 : Ix → Tree := ![
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_6 : ∀ n : Ix, checkTree 14 6 n kval tval (cert14_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_7 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 5,
.leaf 12,
.leaf 6,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_7 : ∀ n : Ix, checkTree 14 7 n kval tval (cert14_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_8 : Ix → Tree := ![
.leaf 13,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 4,
.leaf 12,
.leaf 5,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 5]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_8 : ∀ n : Ix, checkTree 14 8 n kval tval (cert14_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_9 : Ix → Tree := ![
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_9 : ∀ n : Ix, checkTree 14 9 n kval tval (cert14_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_10 : Ix → Tree := ![
.leaf 1,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 4,
.leaf 12,
.leaf 6,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_10 : ∀ n : Ix, checkTree 14 10 n kval tval (cert14_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_11 : Ix → Tree := ![
.leaf 2,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 3]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 150000 in
theorem valid14_11 : ∀ n : Ix, checkTree 14 11 n kval tval (cert14_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases14 (m n : Ix) (u v : ℕ) : Case 14 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 14 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 0 n kval tval _ (valid14_0 n) u v)
  · change Case 14 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 1 n kval tval _ (valid14_1 n) u v)
  · change Case 14 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 2 n kval tval _ (valid14_2 n) u v)
  · change Case 14 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 3 n kval tval _ (valid14_3 n) u v)
  · change Case 14 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 4 n kval tval _ (valid14_4 n) u v)
  · change Case 14 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 5 n kval tval _ (valid14_5 n) u v)
  · change Case 14 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 6 n kval tval _ (valid14_6 n) u v)
  · change Case 14 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 7 n kval tval _ (valid14_7 n) u v)
  · change Case 14 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 8 n kval tval _ (valid14_8 n) u v)
  · change Case 14 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 9 n kval tval _ (valid14_9 n) u v)
  · change Case 14 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 10 n kval tval _ (valid14_10 n) u v)
  · change Case 14 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 11 n kval tval _ (valid14_11 n) u v)
end PebbleH4

namespace PebbleH4

theorem all_cases (k : ℕ) (odd : Odd k) (large : 9 ≤ k) (q : Fin 15) (m n : Ix) (t : ℕ) :
    Case q m n (k:ℤ) (t:ℤ) := by
  obtain ⟨v,hv⟩ := odd
  obtain ⟨u,hu⟩ : ∃ u : ℕ, k=9+2*u := ⟨v-4,by omega⟩
  have hk : (k : ℤ) = 9+2*(u:ℤ) := by exact_mod_cast hu
  rw [hk]
  fin_cases q
  · change Case 0 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases0 m n u t
  · change Case 1 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases1 m n u t
  · change Case 2 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases2 m n u t
  · change Case 3 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases3 m n u t
  · change Case 4 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases4 m n u t
  · change Case 5 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases5 m n u t
  · change Case 6 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases6 m n u t
  · change Case 7 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases7 m n u t
  · change Case 8 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases8 m n u t
  · change Case 9 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases9 m n u t
  · change Case 10 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases10 m n u t
  · change Case 11 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases11 m n u t
  · change Case 12 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases12 m n u t
  · change Case 13 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases13 m n u t
  · change Case 14 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases14 m n u t

end PebbleH4

theorem OMA.solution : OMA.R_oeis_a347637_R1.H4 := PebbleH4.h4_of_cases PebbleH4.all_cases
