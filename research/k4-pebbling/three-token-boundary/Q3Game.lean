import Q3Base
import H4Equiv
import SevenKPart
import OneToken
import Symmetry

namespace PebbleThreeCert
open PebbleH4 OMA.S_oeis_a347637 PebblingLift

def castBoard (p : Position) : Board ℤ := fun i => (p i:ℤ)

private theorem cast_move (k : ℕ) (p : Position) (i j : Fin 4) (legal : k+1≤p i) :
    castBoard (move k p i j) = zmove k (castBoard p) i j := by
  funext w
  by_cases wi : w=i
  · subst w; simp [castBoard,move,zmove,Nat.cast_sub legal]; omega
  · by_cases wj : w=j
    · subst w; simp [castBoard,move,zmove,wi]
    · simp [castBoard,move,zmove,wi,wj]

theorem Landing.reordered {k : ℤ} {w z : Board ℤ} (h : Reordered z w) (l : Landing k w) :
    Landing k z := by
  cases l with
  | row q a b c hd e => exact .row q a b c hd (h.trans e)
  | one x a b c hd e => exact .one x a b c hd (h.trans e)
  | twoCol x a b c hd e => exact .twoCol x a b c hd (h.trans e)
  | twoSplit x y a b hd e => exact .twoSplit x y a b hd (h.trans e)
  | threeMin x a b c hd e => exact .threeMin x a b c hd (h.trans e)

private theorem loss_transport (k : ℕ) (p : Position) (x₀ x₁ x₂ x₃ : ℕ)
    (z₀ z₁ z₂ z₃ : ℤ) (perm : Reordered (castBoard p) ![z₀,z₁,z₂,z₃])
    (h₀ : (x₀:ℤ)=z₀) (h₁ : (x₁:ℤ)=z₁) (h₂ : (x₂:ℤ)=z₂) (h₃ : (x₃:ℤ)=z₃)
    (loss : nextWins k ![x₀,x₁,x₂,x₃]=false) : nextWins k p=false := by
  obtain ⟨e,he⟩ := perm
  let w : Position := ![x₀,x₁,x₂,x₃]
  have hw : castBoard w = ![z₀,z₁,z₂,z₃] := by funext i; fin_cases i <;> simp [w,castBoard,h₀,h₁,h₂,h₃]
  rw [← hw] at he
  have eq : p=w ∘ e := by
    funext i
    have eq := congrFun he i
    change (p i:ℤ)= (w (e i):ℤ) at eq
    exact_mod_cast eq
  rw [eq,PebbleDP.nextWins_perm]
  exact loss

def SmallLoss (k : ℕ) : Prop :=
  (∀ x a b c : ℕ, x≤k → a≤b → b≤c → c≤k → ExactTwo.C x a b c →
    nextWins k ![2*(k+1)+x,a,b,c]=false) ∧
  (∀ x y a b : ℕ, x≤y → y≤k → a≤b → b≤k → ExactTwo.S x y a b →
    nextWins k ![k+1+x,k+1+y,a,b]=false)

private theorem row_answer (k : ℕ) (hk : 5≤k) (odd : (k:ℤ)%2=1) (all : ∀ q, RowClosed q)
    (p : Position) (q : Fin 28) (a b c : ℤ) (domain : Domain q k a b c)
    (perm : Reordered (castBoard p) (layout q k a b c)) (i j : Fin 4) (ne : i≠j) (legal : k+1≤p i) :
    ∃ u v : Fin 4, u≠v ∧ k+1 ≤ move k p i j u ∧ Landing k (castBoard (move k (move k p i j) u v)) := by
  obtain ⟨e,he⟩ := perm
  have leg : (k:ℤ)+1 ≤ layout q k a b c (e i) := by
    change (k:ℤ)+1 ≤ (layout q k a b c ∘ e) i
    rw [←he]; change (k:ℤ)+1≤ (p i:ℤ); exact_mod_cast legal
  obtain ⟨u,v,uv,hu,land⟩ := all q k a b c (by exact_mod_cast hk) odd domain (e i) (e j)
    (e.injective.ne ne) leg
  have h₁ := cast_move k p i j legal
  rw [he,zmove_comp] at h₁
  have hnat : k+1 ≤ move k p i j (e.symm u) := by
    have h := congrFun h₁ (e.symm u)
    simp only [Function.comp_apply,Equiv.apply_symm_apply,castBoard] at h
    rw [← h] at hu
    exact_mod_cast hu
  have h₂ := cast_move k (move k p i j) (e.symm u) (e.symm v) hnat
  rw [h₁,zmove_comp] at h₂
  simp only [Equiv.apply_symm_apply] at h₂
  exact ⟨e.symm u,e.symm v,e.symm.injective.ne uv,hnat,land.reordered ⟨e,h₂⟩⟩

theorem landing_loses (k : ℕ) (hk : 5≤k) (odd : (k:ℤ)%2=1) (all : ∀ q, RowClosed q)
    (small : SmallLoss k) (p : Position) (hp : Landing k (castBoard p)) : nextWins k p=false := by
  suffices hi : ∀ n : ℕ, ∀ d : Position, (∑ i,d i)=n → Landing k (castBoard d) → nextWins k d=false by
    exact hi _ p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d total land
    cases land with
    | row q a b c dom eq =>
      apply Bool.eq_false_iff.mpr
      intro win
      obtain ⟨i,j,ne,legal,bad⟩ := (winning_move k d).mp win
      obtain ⟨u,v,uv,hu,gd⟩ := row_answer k hk odd all d q a b c dom eq i j ne legal
      have h₁ := move_total k d i j ne legal
      have h₂ := move_total k (move k d i j) u v uv hu
      have loss := ih _ (show (∑ w,move k (move k d i j) u v w)<n by omega) _ rfl gd
      have good := (winning_move k _).mpr ⟨u,v,uv,hu,loss⟩
      simp_all
    | one x a b c hd perm =>
      rcases hd with ⟨⟨hx₀,hx₁,ha₀,ha₁,hb₀,hb₁,hc₀,hc₁⟩,h1,h2,h3⟩
      have ex : (x.toNat:ℤ)=x := Int.toNat_of_nonneg hx₀
      have ea : (a.toNat:ℤ)=a := Int.toNat_of_nonneg ha₀
      have eb : (b.toNat:ℤ)=b := Int.toNat_of_nonneg hb₀
      have ec : (c.toNat:ℤ)=c := Int.toNat_of_nonneg hc₀
      apply loss_transport k d (k+1+x.toNat) (a.toNat) (b.toNat) (c.toNat) _ _ _ _ perm <;> try (push_cast; omega)
      apply one_token_of_smallest k _ 0 (by simp)
      · intro i h; fin_cases i <;> simp_all <;> omega
      · intro i h; fin_cases i <;> simp_all <;> omega
    | twoCol x a b c hd perm =>
      rcases hd with ⟨⟨hx₀,hx₁,ha₀,ha₁,hb₀,hb₁,hc₀,hc₁⟩,h1,h2,h3⟩
      have ex : (x.toNat:ℤ)=x := Int.toNat_of_nonneg hx₀
      have ea : (a.toNat:ℤ)=a := Int.toNat_of_nonneg ha₀
      have eb : (b.toNat:ℤ)=b := Int.toNat_of_nonneg hb₀
      have ec : (c.toNat:ℤ)=c := Int.toNat_of_nonneg hc₀
      apply loss_transport k d (2*(k+1)+x.toNat) (a.toNat) (b.toNat) (c.toNat) _ _ _ _ perm <;> try (push_cast; omega)
      apply small.1 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      simpa only [ex,ea,eb,ec] using h3
    | twoSplit x a b c hd perm =>
      rcases hd with ⟨⟨hx₀,hx₁,ha₀,ha₁,hb₀,hb₁,hc₀,hc₁⟩,h1,h2,h3⟩
      have ex : (x.toNat:ℤ)=x := Int.toNat_of_nonneg hx₀
      have ea : (a.toNat:ℤ)=a := Int.toNat_of_nonneg ha₀
      have eb : (b.toNat:ℤ)=b := Int.toNat_of_nonneg hb₀
      have ec : (c.toNat:ℤ)=c := Int.toNat_of_nonneg hc₀
      apply loss_transport k d (k+1+x.toNat) (k+1+a.toNat) (b.toNat) (c.toNat) _ _ _ _ perm <;> try (push_cast; omega)
      apply small.2 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      simpa only [ex,ea,eb,ec] using h3
    | threeMin x a b c hd perm =>
      rcases hd with ⟨⟨hx₀,hx₁,ha₀,ha₁,hb₀,hb₁,hc₀,hc₁⟩,h1,h2,h3⟩
      have ex : (x.toNat:ℤ)=x := Int.toNat_of_nonneg hx₀
      have ea : (a.toNat:ℤ)=a := Int.toNat_of_nonneg ha₀
      have eb : (b.toNat:ℤ)=b := Int.toNat_of_nonneg hb₀
      have ec : (c.toNat:ℤ)=c := Int.toNat_of_nonneg hc₀
      apply loss_transport k d (3*(k+1)+x.toNat) (a.toNat) (b.toNat) (c.toNat) _ _ _ _ perm <;> try (push_cast; omega)
      apply PebblingThree.shapes_lose k (by omega) _ ⟨3,Equiv.refl _,?_⟩
      change PebblingThree.FD k _
      simp [PebblingThree.FD] <;> omega

end PebbleThreeCert
