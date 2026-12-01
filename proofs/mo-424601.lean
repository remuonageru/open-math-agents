import OMAStatements.S_mo_424601
import Mathlib

/-!
# Two-row skew tableaux and the two-tree forest polynomial

Encode a tableau by its rows in reverse order of entry. The ballot condition
characterizes the possible words. Splitting by their last two chronological
letters gives the major-index recurrence, which equals a difference of Gaussian
binomials. Clearing the two forest denominator factors gives an identity whose
multiplicities yield equality at every required root, including at 1.

The enumerator agrees with the skew determinant recorded by Krattenthaler and
Schlosser (2014), Eq. (1.1), and the forest polynomial with Kluge (2012),
Eq. (2). The proof below derives both polynomial formulas directly.
-/

/-! A two-row skew tableau is a binary ballot word with one spare lower entry.
Its descent polynomial satisfies a last-letter recurrence. The difference of
two Gaussian polynomials obeys that recurrence and vanishes on the first
invalid ballot boundary. This gives the major-index polynomial directly.
Source: Per Alexandersson, MathOverflow 424601.
Credit: @remuonageru
-/

/-! Gaussian-binomial identities for the Pascal normalization in MO 424601. -/
namespace ForestGaussian
open Polynomial Finset
noncomputable section

open OMA.S_mo_424601
open private qChoose qInteger from OMAStatements.S_mo_424601

def fac : ℕ → Polynomial ℂ
  | 0 => 1
  | k+1 => qInteger (k+1) * fac k

def G (u d : ℕ) := qChoose (u+d) d

theorem qInteger_add (u d : ℕ) : qInteger (u+d)=qInteger u+ X^u*qInteger d := by
  induction d with
  | zero => simp [qInteger]
  | succ d ih =>
    change qInteger ((u+d)+1) = _
    simp only [qInteger,sum_range_succ] at ih ⊢
    rw [ih,mul_add,pow_add,add_assoc]

theorem qInteger_ne_zero (k : ℕ) : qInteger (k+1) ≠ 0 := by
  intro h
  have hh := congrArg (eval (1:ℂ)) h
  simp [qInteger] at hh
  exact (show (k:ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k) hh

theorem fac_ne_zero (k : ℕ) : fac k ≠ 0 := by
  induction k with
  | zero => simp [fac]
  | succ k ih => exact mul_ne_zero (qInteger_ne_zero k) ih

theorem above {m k : ℕ} (h : m<k) : qChoose m k=0 := by
  induction m generalizing k with
  | zero => cases k <;> simp_all [qChoose]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k => simp [qChoose, ih (k:=k+1) (by omega), ih (k:=k) (by omega)]

theorem g_bottom (u : ℕ) : G u 0=1 := by cases u <;> rfl
theorem g_left (d : ℕ) : G 0 d=1 := by
  have h (k : ℕ) : qChoose k k=1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [qChoose,above (m:=k) (k:=k+1) (by omega),ih]
  simpa [G] using h d

theorem g_pascal (u d : ℕ) :
    G (u+1) (d+1)=G u (d+1)+X^(u+1)*G (u+1) d := by
  simp only [G]
  rw [show (u+1)+(d+1)=(u+(d+1))+1 by omega, qChoose]
  rw [show u+(d+1)-d=u+1 by omega,show u+(d+1)=u+1+d by omega]

/-- No division by a polynomial is needed in the factorial formula. -/
theorem factorial (u d : ℕ) : G u d * fac u * fac d=fac (u+d) := by
  induction u generalizing d with
  | zero => simp [g_left,fac]
  | succ u top =>
    induction d with
    | zero => simp [g_bottom,fac]
    | succ d side =>
      have L := top (d+1)
      have R := side
      have hsum := qInteger_add (u+1) (d+1)
      have eq : u+(d+1)=u+1+d := by omega
      rw [g_pascal]
      calc
        _ = qInteger (u+1)*(G u (d+1)*fac u*fac (d+1)) +
            X^(u+1)*qInteger (d+1)*(G (u+1) d*fac (u+1)*fac d) := by
               simp only [fac];ring
        _ = (qInteger (u+1)+X^(u+1)*qInteger (d+1))*fac (u+1+d) := by rw [L,R,eq];ring
        _ = _ := by rw [←hsum]; rfl

theorem g_symm (u d : ℕ) : G u d=G d u := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne_zero u) (fac_ne_zero d))
  calc
    _ = fac (u+d) := by rw [←mul_assoc,factorial]
    _ = fac (d+u) := by rw [Nat.add_comm u d]
    _ = _ := by rw [mul_comm (fac u) (fac d),←mul_assoc,factorial]

theorem g_raise_left (u d : ℕ) :
    qInteger (u+1) * G (u+1) d = qInteger (u+d+1) * G u d := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne_zero u) (fac_ne_zero d))
  have L := factorial (u+1) d
  have R := factorial u d
  calc
    _ = G (u+1) d * fac (u+1) * fac d := by rw [fac];ring
    _ = fac (u+d+1) := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using L
    _ = _ := by rw [fac,←R];ring

theorem g_raise_right (u d : ℕ) :
    qInteger (d+1) * G u (d+1) = qInteger (u+d+1) * G u d := by
  simpa only [g_symm (d+1) u,g_symm d u,Nat.add_comm d u] using g_raise_left d u

theorem choose_raise_right (m k : ℕ) (h : k ≤ m) :
    qInteger (k+1) * qChoose (m+1) (k+1) = qInteger (m+1) * qChoose m k := by
  simpa only [G,←Nat.add_assoc,Nat.sub_add_cancel h]
    using g_raise_right (m-k) k

theorem choose_raise_left (m k : ℕ) (h : k ≤ m) :
    qInteger (m+1-k) * qChoose (m+1) k = qInteger (m+1) * qChoose m k := by
  have a : m+1-k=m-k+1 := by omega
  have b : m-k+1+k=m+1 := by omega
  simpa only [G,a,b,Nat.sub_add_cancel h] using g_raise_left (m-k) k

theorem qInteger_geom (n : ℕ) : (X-1) * qInteger n = X^n-1 := by
  induction n with
  | zero => simp [qInteger]
  | succ n ih =>
    simp only [qInteger,sum_range_succ] at ih ⊢
    rw [mul_add,ih,pow_succ]
    ring

theorem g_power_ratio (u d : ℕ) :
    (X^(u+1)-1)*G (u+1) d = (X^(u+d+1)-1)*G u d := by
  rw [←qInteger_geom,←qInteger_geom,mul_assoc,g_raise_left,←mul_assoc]

end
end ForestGaussian

/-! Ballot words are written in reverse chronological order. A true letter is
a lower-row entry and a false letter is an upper-row entry. -/
namespace ForestBallot
open Finset Polynomial

def ballot : List Bool → Prop
  | [] => True
  | b::w => ballot w ∧ (b::w).count true ≤ (b::w).count false+1

def major : List Bool → ℕ
  | [] => 0
  | b::w => major w + if b=true ∧ w.head?=some false then w.length else 0

private def prepend (b : Bool) (S : Finset (List Bool)) : Finset (List Bool) :=
  S.image (b :: ·)

@[simp] private theorem mem_prepend {b : Bool} {S : Finset (List Bool)} {x : List Bool} :
    x ∈ prepend b S ↔ ∃ w ∈ S, b::w=x := Finset.mem_image

private theorem prep_disjoint (S T : Finset (List Bool)) :
    Disjoint (prepend false S) (prepend true T) := by
  apply disjoint_left.mpr
  intro z hz ht
  obtain ⟨w, _, rfl⟩ := mem_prepend.mp hz
  obtain ⟨v, _, hv⟩ := mem_prepend.mp ht
  cases hv

def words : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | u+1, 0 => prepend false (words u 0)
  | 0, d+1 => if d=0 then prepend true (words 0 d) else ∅
  | u+1, d+1 => if d≤u+1 then prepend false (words u (d+1)) ∪ prepend true (words (u+1) d) else ∅

theorem mem_words {w : List Bool} {u d : ℕ} :
    w ∈ words u d ↔ w.count false=u ∧ w.count true=d ∧ ballot w := by
  induction w generalizing u d with
  | nil => cases u <;> cases d <;> simp [words,ballot] <;> split <;> simp
  | cons b w ih =>
    cases b <;> cases u <;> cases d <;>
      simp [words,ballot,ih] <;>
      (try split_ifs) <;> simp_all

private theorem count_length (w : List Bool) : w.length=w.count false+w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [List.length_cons,List.count_cons] <;> simp <;> omega

theorem word_length {w : List Bool} {u d : ℕ} (h : w ∈ words u d) : w.length=u+d := by
  rw [count_length,(mem_words.mp h).1,(mem_words.mp h).2.1]

noncomputable def enumerator (u d : ℕ) : ℂ[X] := ∑ w ∈ words u d, X^major w

private theorem sum_prepend (b : Bool) (S : Finset (List Bool)) (f : List Bool → ℂ[X]) :
    (∑ w ∈ prepend b S, f w) = ∑ w ∈ S, f (b::w) :=
  sum_image (fun _ _ _ _ h => List.cons.inj h |>.2)

private theorem weight_top (w : List Bool) : (X:ℂ[X])^major (false::w) = X^major w := by
  simp [major]

theorem enumerator_base_top (u : ℕ) : enumerator u 0 = 1 := by
  induction u with
  | zero => simp [enumerator,words,major]
  | succ u ih => simpa [enumerator,words,sum_prepend,weight_top] using ih

theorem enumerator_base_left : enumerator 0 1 = 1 := by
  simp [enumerator,words,sum_prepend,major]

theorem outside (u d : ℕ) (h : u+1<d) : enumerator u d=0 := by
  have empty : words u d=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    rcases mem_words.mp hw with ⟨hu,hd,hb⟩
    cases w with
    | nil => simp at hd; omega
    | cons b w => exact (not_le_of_gt h) (hu ▸ hd ▸ hb.2)
  simp [enumerator,empty]

private theorem top_filter (u d : ℕ) :
    (words (u+1) d).filter (fun w => w.head?=some false) = prepend false (words u d) := by
  ext w
  cases w with
  | nil => simp
  | cons b w =>
    cases b
    · simp [mem_words,ballot]
      intro hu hd hb
      cases w with
      | nil => simp
      | cons a v => have := hb.2; omega
    · simp

/-- Appending a lower cell adds a descent exactly when the previous entry was in
the upper row. Appending an upper cell preserves all descent positions. -/
theorem enumerator_step (u d : ℕ) (valid : d≤u+1) :
    enumerator (u+1) (d+1) = enumerator u (d+1) + enumerator (u+1) d +
      ((X:ℂ[X])^(u+d+1)-1)*enumerator u d := by
  let q : ℂ[X] := (X:ℂ[X])^(u+d+1)-1
  have term w (hw : w ∈ words (u+1) d) :
      (X:ℂ[X])^major (true::w) = X^major w +
        (if w.head?=some false then q*X^major w else 0) := by
    have hlen : w.length=u+d+1 := (word_length hw).trans (by omega)
    by_cases hh : w.head?=some false
    · simp [major,hh,hlen,q,pow_add]
      ring
    · simp [major,hh]
  have corr : (∑ w ∈ words (u+1) d, if w.head?=some false then q*X^major w else 0) =
      q*enumerator u d := by
    rw [←sum_filter,top_filter,sum_prepend]
    simp only [weight_top,←Finset.mul_sum,enumerator]
  change (∑ w ∈ words (u+1) (d+1), (X:ℂ[X])^major w) = _
  rw [words,if_pos valid,sum_union (prep_disjoint _ _),sum_prepend,sum_prepend]
  simp only [weight_top]
  rw [sum_congr rfl term, sum_add_distrib, corr]
  change enumerator u (d+1)+(enumerator (u+1) d+q*enumerator u d) = _
  rw [←add_assoc]

end ForestBallot

namespace ForestBallot
open Polynomial

/-- Shifting the two row sizes by (+2,−2) preserves total length. A negative
lower row size contributes zero. -/
private noncomputable def reflected (G : ℕ → ℕ → ℂ[X]) (u : ℕ) : ℕ → ℂ[X]
  | 0 => 0
  | 1 => 0
  | d+2 => G (u+2) d

private theorem reflected_step (G : ℕ → ℕ → ℂ[X]) (zero : ∀ u, G u 0=1)
    (step : ∀ u d, G (u+1) (d+1) = G u (d+1) + G (u+1) d +
      ((X:ℂ[X])^(u+d+1)-1)*G u d) (u d : ℕ) :
    reflected G (u+1) (d+1) = reflected G u (d+1) + reflected G (u+1) d +
      ((X:ℂ[X])^(u+d+1)-1)*reflected G u d := by
  rcases d with _|(_|k)
  · simp [reflected]
  · simp [reflected,zero]
  · simpa only [reflected,show u+1+2=u+2+1 by omega,
      show u+(k+1+1)+1=(u+2)+k+1 by omega] using step (u+2) k

/-- The major-index polynomial of ballot row words with one spare lower entry
is the difference of two Gaussian polynomials. The lemma only needs the
three-term Gaussian recurrence, two edge values, and symmetry. -/
theorem enumerator_formula (G : ℕ → ℕ → ℂ[X]) (edge : ∀ u, G u 0=1)
    (symm : ∀ u d, G u d=G d u)
    (step : ∀ u d, G (u+1) (d+1) = G u (d+1) + G (u+1) d +
      ((X:ℂ[X])^(u+d+1)-1)*G u d) (u d : ℕ) (bounds : d≤u+2) :
    enumerator u d = G u d - (if 2≤d then G (u+2) (d-2) else 0) := by
  have aux (u d : ℕ) (bounds : d≤u+2) : enumerator u d = G u d - reflected G u d := by
    have wall (k : ℕ) : enumerator k (k+2) = G k (k+2)-reflected G k (k+2) := by
      rw [outside _ _ (by omega), reflected, symm k (k+2), sub_self]
    induction u generalizing d with
    | zero =>
      interval_cases d
      · simp [reflected,edge,enumerator_base_top]
      · rw [enumerator_base_left,symm,edge]; simp [reflected]
      · exact wall 0
    | succ u ih =>
      induction d with
      | zero => simp [reflected,edge,enumerator_base_top]
      | succ d ihd =>
        by_cases good : d≤u+1
        · rw [enumerator_step u d good,ih (d+1) (by omega),ihd (by omega),ih d (by omega)]
          rw [step,reflected_step G edge step]
          ring
        · have he : d+1=(u+1)+2 := by omega
          rw [he]
          exact wall (u+1)
  rw [aux u d bounds]
  rcases d with _|(_|k) <;> simp [reflected]

/-- The last-letter recurrence follows from ordinary Gaussian Pascal and one
adjacent-rectangle ratio, with the denominator already cleared. -/
theorem enumerator_gaussian (G : ℕ → ℕ → ℂ[X]) (edge : ∀ u, G u 0=1)
    (symm : ∀ u d, G u d=G d u)
    (pascal : ∀ u d, G (u+1) (d+1) = G u (d+1) + (X:ℂ[X])^(u+1)*G (u+1) d)
    (ratio : ∀ u d, ((X:ℂ[X])^(u+1)-1)*G (u+1) d =
      ((X:ℂ[X])^(u+d+1)-1)*G u d)
    (u d : ℕ) (hd : d≤u+2) :
    enumerator u d = G u d - (if 2≤d then G (u+2) (d-2) else 0) := by
  apply enumerator_formula G edge symm _ u d hd
  intro u d
  rw [pascal, ←ratio]
  ring

end ForestBallot

namespace ForestBallot
open OMA.S_mo_424601
open private Cells majorIndex from OMAStatements.S_mo_424601

/-- The final entry of a standard tableau is recorded first in the reversed row word. -/
def encodeRow {n : ℕ} (T : Cells n ≃ Fin (3*n)) : List Bool :=
  (List.ofFn fun i => decide ((T.symm i).val.1 = 1)).reverse

private def previous {n : ℕ} (i : Fin n) : Fin n :=
  ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

private theorem binary_rise : ∀ a b : Fin 2, a < b ↔ (b=1 ∧ a≠1) := by decide +kernel

private theorem major_rows {n : ℕ} (f : Fin n → Fin 2) :
    major ((List.ofFn fun i => decide (f i=1)).reverse) =
      ∑ i : Fin n, if (0 < i.val) ∧ (f (previous i) < f i) then i.val else 0 := by
  induction n with
  | zero => simp [major]
  | succ n ih =>
    let init (i : Fin n) := f i.castSucc
    rw [List.ofFn_succ_last, List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,major,
      List.length_reverse,List.length_ofFn]
    rw [Fin.sum_univ_castSucc]
    change major (List.ofFn (fun i => decide (init i=1))).reverse + _ = _
    rw [ih init]
    congr 1
    cases n with
    | zero => simp
    | succ k =>
      let g (i : Fin (k+1)) : Bool := decide (f i.castSucc=1)
      have head : (List.ofFn g).reverse.head?=some (g (Fin.last k)) := by
        rw [List.ofFn_succ_last, List.reverse_append]
        simp
      change (if decide (f (Fin.last (k+1))=1)=true ∧ (List.ofFn g).reverse.head?=some false
        then k+1 else 0) = _
      rw [head]
      have prev : previous (Fin.last (k+1)) = (Fin.last k).castSucc := rfl
      simp [g,prev,binary_rise,Fin.val_last]

/-- The recursive word statistic agrees with the source major index on every
tableau filling, before the standardness constraint. -/
theorem major_encodeRow {n : ℕ} (T : Cells n ≃ Fin (3*n)) :
    major (encodeRow T) = majorIndex T :=
  major_rows (fun i => (T.symm i).val.1)

end ForestBallot

namespace ForestBallot
open Finset

def prefixCount {N : ℕ} (f : Fin N → Bool) (b : Bool) (k : ℕ) : ℕ :=
  (univ.filter fun i => i.val<k ∧ f i=b).card

private theorem prefix_as_sum {N : ℕ} (f : Fin N → Bool) (b : Bool) (k : ℕ) :
    prefixCount f b k = ∑ i, if i.val<k ∧ f i=b then 1 else 0 := by
  simp only [prefixCount,Finset.card_filter]

private theorem prefix_split {n : ℕ} (f : Fin (n+1) → Bool) (b : Bool) (k : ℕ) :
    prefixCount f b k = prefixCount (fun i => f i.castSucc) b k +
      (if n<k ∧ f (Fin.last n)=b then 1 else 0) := by
  rw [prefix_as_sum, Fin.sum_univ_castSucc, prefix_as_sum]
  rfl

theorem full_prefix {n : ℕ} (f : Fin n → Bool) (b : Bool) (k : ℕ) (hk : n≤k) :
    prefixCount f b k = (univ.filter fun i => f i=b).card := by
  unfold prefixCount
  congr 1
  ext i
  simp [show i.val<k from lt_of_lt_of_le i.isLt hk]

theorem count_of_rows {n : ℕ} (f : Fin n → Bool) (b : Bool) :
    (List.ofFn f).reverse.count b = (univ.filter fun i => f i=b).card := by
  rw [←full_prefix f b n le_rfl]
  induction n with
  | zero => simp [prefixCount]
  | succ n ih =>
    rw [List.ofFn_succ_last, List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
    rw [List.count_cons, ih, prefix_split,full_prefix _ _ (n+1) (by omega),full_prefix _ _ n le_rfl]
    simp only [Nat.lt_succ_self,true_and,beq_iff_eq]

/-- The ballot condition on a reversed row list depends only on the sizes of
the two color classes on every initial interval of labels. -/
theorem ballot_of_rows {N : ℕ} (f : Fin N → Bool) :
    ballot (List.ofFn f).reverse ↔ ∀ k, k≤N →
      prefixCount f true k ≤ prefixCount f false k+1 := by
  induction N with
  | zero => simp [prefixCount,ballot]
  | succ N ih =>
    let init (i : Fin N) := f i.castSucc
    have decomp : (List.ofFn f).reverse = f (Fin.last N) :: (List.ofFn init).reverse := by
      rw [List.ofFn_succ_last,List.reverse_append]; simp [init]
    rw [decomp, ballot, ←decomp, ih init, count_of_rows, count_of_rows]
    have pre (b : Bool) (k : ℕ) (hk : k≤N) : prefixCount f b k = prefixCount init b k := by
      rw [prefix_split]
      simp [show ¬N<k by omega,init]
    constructor
    · rintro ⟨p,last⟩ k hk
      by_cases small : k≤N
      · rw [pre _ _ small,pre _ _ small]
        exact p k small
      · rw [full_prefix _ _ _ (by omega),full_prefix _ _ _ (by omega)]
        exact last
    · intro p
      refine ⟨fun k hk => ?_,?_⟩
      · rw [←pre _ _ hk,←pre _ _ hk]
        exact p k (by omega)
      · simpa only [full_prefix _ _ (N+1) le_rfl] using p (N+1) le_rfl

end ForestBallot

namespace ForestBallot
open OMA.S_mo_424601 Finset
open private Cells isStandard from OMAStatements.S_mo_424601
open scoped Classical

private def rowBit {n : ℕ} (T : Cells n ≃ Fin (3*n)) (k : Fin (3*n)) : Bool :=
  decide ((T.symm k).val.1=1)

private def bottom {n : ℕ} (j : Fin n) : Cells n :=
  ⟨(1,⟨j.val,by omega⟩),Or.inr ⟨rfl,j.isLt⟩⟩

private theorem lower_card {n : ℕ} (T : Cells n ≃ Fin (3*n)) :
    (univ.filter fun i => rowBit T i=true).card = n := by
  have eq : (univ : Finset (Fin n)).card = (univ.filter fun i => rowBit T i=true).card := by
    apply card_bij (fun j _ => T (bottom j))
    · intro j _
      simp [rowBit,bottom]
    · intro i _ j _ he
      exact Fin.ext (congrArg (fun x : Cells n => x.val.2.val) (T.injective he))
    · intro i hi
      have hrow : (T.symm i).val.1=1 := of_decide_eq_true (mem_filter.mp hi).2
      have hcol : (T.symm i).val.2.val<n := by
        rcases (T.symm i).property with ht|hb
        · rw [hrow] at ht; exact (by omega : False).elim
        · exact hb.2
      refine ⟨⟨_,hcol⟩, mem_univ _,?_⟩
      apply T.symm.injective
      rw [T.symm_apply_apply]
      exact Subtype.ext (Prod.ext hrow.symm rfl)
  simpa using eq.symm

private def topAt {n : ℕ} (col : Fin (2*n+1)) (hc : 0<col.val) : Cells n :=
  ⟨(0,col), Or.inl ⟨rfl,hc⟩⟩

private theorem prefix_of_standard {n : ℕ} (T : Cells n ≃ Fin (3*n)) (std : isStandard T)
    (k : ℕ) : prefixCount (rowBit T) true k ≤ prefixCount (rowBit T) false k+1 := by
  let B := univ.filter fun i : Fin (3*n) => i.val<k ∧ rowBit T i=true
  let U := univ.filter fun i : Fin (3*n) => i.val<k ∧ rowBit T i=false
  let lift (i : Fin (3*n)) : Option (Fin (3*n)) := if h : 0<(T.symm i).val.2.val
    then some (T (topAt (T.symm i).val.2 h)) else none
  have row {i : Fin (3*n)} (hi : i∈B) : (T.symm i).val.1=1 :=
    of_decide_eq_true (mem_filter.mp hi).2.2
  let V := insert none (U.image some)
  have maps : Set.MapsTo lift B V := by
    intro i hi
    by_cases h : 0<(T.symm i).val.2.val
    · let j := topAt (T.symm i).val.2 h
      have lm : T j < T (T.symm i) := by
        apply std
        exact Or.inr ⟨rfl,by change (0 : Fin 2) < (T.symm i).val.1; rw [row hi]; decide⟩
      have hl : (T j).val < k := lt_trans (by simpa using lm : T j < i) (mem_filter.mp hi).2.1
      have hb : rowBit T (T j)=false := by simp [j,topAt,rowBit]
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨T j, mem_filter.mpr ⟨mem_univ _,hl,hb⟩,by simp only [lift,dif_pos h,j]⟩
    · change lift i ∈ V
      rw [show lift i=none from dif_neg h]
      exact mem_insert_self _ _
  have inj : (B : Set (Fin (3*n))).InjOn lift := by
    intro x hx y hy he
    apply T.symm.injective
    apply Subtype.ext
    apply Prod.ext ((row hx).trans (row hy).symm)
    by_cases ex : 0<(T.symm x).val.2.val <;> by_cases ey : 0<(T.symm y).val.2.val
    · simp only [lift,dif_pos ex,dif_pos ey,Option.some.injEq] at he
      have hh := T.injective he
      have hc := congrArg (fun z : Cells n => z.val.2) hh
      exact hc
    · simp only [lift,dif_pos ex,dif_neg ey,reduceCtorEq] at he
    · simp only [lift,dif_neg ex,dif_pos ey,reduceCtorEq] at he
    · exact Fin.ext (by omega)
  have bound := card_le_card_of_injOn lift maps inj
  have extra : V.card=U.card+1 := by
    rw [show V=insert none (U.image some) from rfl, card_insert_of_notMem (by simp),
      card_image_of_injective _ (Option.some_injective _)]
  rw [extra] at bound
  exact bound

/-- Reading increasing rows and columns in label order gives an admissible
word. Every lower cell except the first has a distinct earlier cell above
it, so every prefix has at most one more lower entry than upper entries. -/
theorem encodeRow_mem_words {n : ℕ} (T : Cells n ≃ Fin (3*n)) (std : isStandard T) :
    encodeRow T ∈ words (2*n) n := by
  have length_eq (w : List Bool) : w.length=w.count false+w.count true := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp only [List.length_cons,List.count_cons] <;> simp <;> omega
  change (List.ofFn (rowBit T)).reverse ∈ words (2*n) n
  apply mem_words.mpr
  have cnt := (count_of_rows (rowBit T) true).trans (lower_card T)
  have len := length_eq (List.ofFn (rowBit T)).reverse
  simp only [List.length_reverse,List.length_ofFn] at len
  exact ⟨by omega,cnt,(ballot_of_rows _).mpr (fun k _ => prefix_of_standard T std k)⟩

end ForestBallot

namespace ForestBallot
open Finset
open OMA.S_mo_424601
open private Cells isStandard from OMAStatements.S_mo_424601

/-- The rth occurrence of a color lies in a prefix exactly when the prefix has more than r occurrences. -/
private theorem rank_in_prefix {N m : ℕ} (f : Fin N → Bool) (b : Bool)
    (h : (univ.filter fun i => f i = b).card = m) (r : Fin m) (k : ℕ) :
    ((univ.filter fun i => f i = b).orderEmbOfFin h r).val < k ↔ r.val < prefixCount f b k := by
  let S := univ.filter fun i => f i = b
  let e := S.orderEmbOfFin h
  let A := univ.filter fun j : Fin m => (e j).val < k
  have cut : prefixCount f b k = A.card := by
    have eq : (univ.filter fun i : Fin N => i.val < k ∧ f i=b) = S.filter (fun i => i.val < k) := by
      ext i
      simp [S, and_comm]
    change (univ.filter fun i : Fin N => i.val < k ∧ f i=b).card = _
    rw [eq, ← S.map_orderEmbOfFin_univ h, filter_map, card_map]
    rfl
  rw [cut]
  change (e r).val < k ↔ _
  constructor
  · intro hr
    have incl : Iic r ⊆ A := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (e.monotone (mem_Iic.mp hx)) hr⟩
    simpa using card_le_card incl
  · intro hr
    by_contra! hge
    have incl : A ⊆ Iio r := by
      intro x hx
      apply mem_Iio.mpr
      by_contra! hxr
      have hsmall := (mem_filter.mp hx).2
      exact (not_lt_of_ge (le_trans hge (e.monotone hxr))) hsmall
    have hb := card_le_card incl
    simp at hb
    omega

private def rowCoord {n : ℕ} (c : Cells n) : Fin (2*n) ⊕ Fin n :=
  if hr : c.val.1.val = 0 then
    .inl ⟨c.val.2.val-1, by rcases c.property with ht|hb <;> have := c.val.2.isLt <;> omega⟩
  else .inr ⟨c.val.2.val, by rcases c.property with ht|hb <;> omega⟩

private def cellAt {n : ℕ} : Fin (2*n) ⊕ Fin n → Cells n
  | .inl j => ⟨(0, ⟨j.val+1, by omega⟩), Or.inl ⟨rfl, by simp⟩⟩
  | .inr j => ⟨(1, ⟨j.val, by omega⟩), Or.inr ⟨rfl, j.isLt⟩⟩

private def rowEquiv (n : ℕ) : Cells n ≃ Fin (2*n) ⊕ Fin n where
  toFun := rowCoord
  invFun := cellAt
  left_inv c := by
    rcases c with ⟨⟨r,j⟩,hc⟩
    rcases hc with ⟨hr,hj⟩|⟨hr,hj⟩
    · have r0 : r = 0 := Fin.ext hr
      subst r
      simp [rowCoord,cellAt, Nat.sub_add_cancel hj]
    · have r1 : r = 1 := Fin.ext hr
      subst r
      simp [rowCoord,cellAt]
  right_inv x := by cases x with | inl i => simp [rowCoord,cellAt] | inr i => simp [rowCoord,cellAt]

private def fill {n : ℕ} (f : Fin (3*n) → Bool)
    (hu : (univ.filter fun i => f i=false).card = 2*n)
    (hd : (univ.filter fun i => f i=true).card = n) : Cells n ≃ Fin (3*n) := by
  classical
  let U := univ.filter (fun i => f i=false)
  let D := univ.filter (fun i => f i=true)
  let assemble : U ⊕ D ≃ Fin (3*n) := {
    toFun := Sum.elim Subtype.val Subtype.val
    invFun := fun i => if h : f i = false then .inl ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩⟩
      else .inr ⟨i, mem_filter.mpr ⟨mem_univ i, by simpa using h⟩⟩
    left_inv := by
      intro x
      cases x with
      | inl i => simp [show f i.val=false from (mem_filter.mp i.property).2]
      | inr i => simp [show f i.val=true from (mem_filter.mp i.property).2]
    right_inv := by intro i; dsimp only; split <;> rfl }
  exact (rowEquiv n).trans (((U.orderIsoOfFin hu).toEquiv.sumCongr (D.orderIsoOfFin hd).toEquiv).trans assemble)

private theorem fill_top {n : ℕ} (f : Fin (3*n) → Bool)
    (hu : (univ.filter fun i => f i=false).card = 2*n)
    (hd : (univ.filter fun i => f i=true).card = n) (j : Fin (2*n)) :
    fill f hu hd (cellAt (.inl j)) = (univ.filter fun i => f i=false).orderEmbOfFin hu j := by
  rfl

private theorem fill_bot {n : ℕ} (f : Fin (3*n) → Bool)
    (hu : (univ.filter fun i => f i=false).card = 2*n)
    (hd : (univ.filter fun i => f i=true).card = n) (j : Fin n) :
    fill f hu hd (cellAt (.inr j)) = (univ.filter fun i => f i=true).orderEmbOfFin hd j := by
  rfl

private theorem fill_row {n : ℕ} (f : Fin (3*n) → Bool)
    (hu : (univ.filter fun i => f i=false).card = 2*n)
    (hd : (univ.filter fun i => f i=true).card = n) (c : Cells n) :
    f (fill f hu hd c) = decide (c.val.1=1) := by
  obtain ⟨v,rfl⟩ := (rowEquiv n).symm.surjective c
  change f (fill f hu hd (cellAt v)) = decide ((cellAt v).val.1=1)
  cases v with
  | inl j => rw [fill_top]; exact (mem_filter.mp ((univ.filter fun i => f i=false).orderEmbOfFin_mem hu j)).2
  | inr j => rw [fill_bot]; exact (mem_filter.mp ((univ.filter fun i => f i=true).orderEmbOfFin_mem hd j)).2

private theorem fill_standard {n : ℕ} (f : Fin (3*n) → Bool)
    (hu : (univ.filter fun i => f i=false).card = 2*n)
    (hd : (univ.filter fun i => f i=true).card = n)
    (hb : ∀ k, k≤3*n → prefixCount f true k ≤ prefixCount f false k+1) :
    isStandard (fill f hu hd) := by
  intro a b
  obtain ⟨a,rfl⟩ := (rowEquiv n).symm.surjective a
  obtain ⟨b,rfl⟩ := (rowEquiv n).symm.surjective b
  change (((cellAt a).val.1 = (cellAt b).val.1 ∧ (cellAt a).val.2 < (cellAt b).val.2) ∨
      ((cellAt a).val.2 = (cellAt b).val.2 ∧ (cellAt a).val.1 < (cellAt b).val.1)) →
    fill f hu hd (cellAt a) < fill f hu hd (cellAt b)
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      intro h
      rw [fill_top, fill_top]
      exact ((univ.filter fun i => f i=false).orderEmbOfFin hu).strictMono (by simpa [cellAt] using h)
    | inr b =>
      intro h
      have col : a.val+1=b.val := by simpa [cellAt, Fin.mk_eq_mk] using h
      rw [fill_top, fill_bot]
      let q := (univ.filter fun i => f i=true).orderEmbOfFin hd b
      let p := (univ.filter fun i => f i=false).orderEmbOfFin hu a
      have right : b.val < prefixCount f true (q.val+1) :=
        (rank_in_prefix f true hd b (q.val+1)).1 (Nat.lt_succ_self _)
      have bound := hb (q.val+1) q.isLt
      have h₁ : p.val < q.val+1 := (rank_in_prefix f false hu a (q.val+1)).2 (by omega)
      have fp : f p = false := (mem_filter.mp ((univ.filter fun i => f i=false).orderEmbOfFin_mem hu a)).2
      have fq : f q = true := (mem_filter.mp ((univ.filter fun i => f i=true).orderEmbOfFin_mem hd b)).2
      have hne : p.val ≠ q.val := fun h => by rw [Fin.ext h, fq] at fp; contradiction
      change p.val < q.val
      omega
  | inr a =>
    cases b with
    | inl b => simp [cellAt]
    | inr b =>
      intro h
      rw [fill_bot, fill_bot]
      exact ((univ.filter fun i => f i=true).orderEmbOfFin hd).strictMono (by simpa [cellAt] using h)

/-- Increasing occurrences in each row give the unique filling for a ballot word.
The column inequality follows by counting both colors just after the lower entry. -/
theorem encodeRow_surjective (n : ℕ) (w : List Bool) (hw : w ∈ words (2*n) n) :
    ∃ T : Cells n ≃ Fin (3*n), isStandard T ∧ encodeRow T=w := by
  let N := 3*n
  have len : w.reverse.length = N := by rw [List.length_reverse,word_length hw]; dsimp [N]; omega
  let f : Fin N → Bool := fun i => w.reverse.get (Fin.cast len.symm i)
  have hf : (List.ofFn f).reverse=w := by
    have e := (List.ofFn_congr len w.reverse.get).symm.trans (List.ofFn_get _)
    exact (congrArg List.reverse e).trans (List.reverse_reverse _)
  obtain ⟨hu,hd,hb⟩ := mem_words.mp hw
  rw [←hf,count_of_rows] at hu hd
  rw [←hf,ballot_of_rows] at hb
  refine ⟨fill f hu hd,fill_standard f hu hd hb,?_⟩
  rw [←hf]
  unfold encodeRow
  congr 2
  funext i
  simpa using (fill_row f hu hd ((fill f hu hd).symm i)).symm

end ForestBallot

namespace ForestBallot
open OMA.S_mo_424601
open private qChoose from OMAStatements.S_mo_424601

theorem two_row_word_polynomial (n : ℕ) :
    enumerator (2*n) n = qChoose (3*n) n - (if 2≤n then qChoose (3*n) (n-2) else 0) := by
  rw [enumerator_gaussian ForestGaussian.G ForestGaussian.g_bottom ForestGaussian.g_symm
    ForestGaussian.g_pascal ForestGaussian.g_power_ratio (2*n) n (by omega)]
  simp only [ForestGaussian.G]
  by_cases h : 2≤n
  · simp only [if_pos h,show 2*n+n=3*n by omega,show 2*n+2+(n-2)=3*n by omega]
  · simp only [if_neg h,show 2*n+n=3*n by omega]

end ForestBallot

namespace ForestBallot
open OMA.S_mo_424601 Finset Polynomial
open private Cells isStandard majorIndex tableauPolynomial qChoose from OMAStatements.S_mo_424601
open scoped Classical

/-- The row sequence determines a tableau with increasing rows. In each row,
the two increasing maps have the same set of occupied entries. -/
theorem encodeRow_injective {n : ℕ} {T U : Cells n ≃ Fin (3*n)}
    (hT : isStandard T) (hU : isStandard U) (same : encodeRow T=encodeRow U) : T=U := by
  have sameBool := List.ofFn_inj.mp (List.reverse_inj.mp same)
  have recover : ∀ a b : Fin 2, decide (a=1)=decide (b=1) → a=b := by decide +kernel
  have eqrow (k : Fin (3*n)) : (T.symm k).val.1 = (U.symm k).val.1 :=
    recover _ _ (congrFun sameBool k)
  let J (r : Fin 2) := {j : Fin (2*n+1) // (r.val=0 ∧ 0<j.val) ∨ (r.val=1 ∧ j.val<n)}
  let cell (r : Fin 2) (j : J r) : Cells n := ⟨(r,j.val),j.property⟩
  have mono (A : Cells n ≃ Fin (3*n)) (std : isStandard A) (r : Fin 2) :
      StrictMono (fun j : J r => A (cell r j)) := by
    intro i j hij
    exact std _ _ (Or.inl ⟨rfl,hij⟩)
  have subset (A B : Cells n ≃ Fin (3*n))
      (eqr : ∀ k, (A.symm k).val.1=(B.symm k).val.1) (r : Fin 2) :
      Set.range (fun j : J r => A (cell r j)) ⊆ Set.range (fun j : J r => B (cell r j)) := by
    rintro _ ⟨j,rfl⟩
    let p := B.symm (A (cell r j))
    have hr : p.val.1=r := by simpa [p,cell] using (eqr (A (cell r j))).symm
    let b : J r := ⟨p.val.2,hr ▸ p.property⟩
    have hcell : cell r b=p := Subtype.ext (Prod.ext hr.symm rfl)
    exact ⟨b,by change B (cell r b)=_; rw [hcell]; exact B.apply_symm_apply _⟩
  have rowmap (r : Fin 2) : (fun j : J r => T (cell r j))=(fun j : J r => U (cell r j)) :=
    ((mono T hT r).range_inj (mono U hU r)).mp
      (Set.Subset.antisymm (subset T U eqrow r) (subset U T (fun k => (eqrow k).symm) r))
  apply Equiv.ext
  rintro ⟨⟨r,j⟩,hj⟩
  exact congrFun (rowmap r) ⟨j,hj⟩

/-- A bijection between the admissible words and standard tableaux gives the
source Gaussian difference, with the original major index and q-binomial. -/
theorem tableau_polynomial_of_words (n : ℕ)
    (into : ∀ T : Cells n ≃ Fin (3*n), isStandard T → encodeRow T ∈ words (2*n) n)
    (onto : ∀ w ∈ words (2*n) n, ∃ T : Cells n ≃ Fin (3*n), isStandard T ∧ encodeRow T=w) :
    tableauPolynomial n = qChoose (3*n) n - (if 2≤n then qChoose (3*n) (n-2) else 0) := by
  classical
  apply Eq.trans _ (two_row_word_polynomial n)
  unfold tableauPolynomial enumerator
  apply sum_bij (fun T _ => encodeRow T)
  · exact fun T ht => into T (mem_filter.mp ht).2
  · exact fun _ ht _ hu hh => encodeRow_injective (mem_filter.mp ht).2 (mem_filter.mp hu).2 hh
  · intro w hw
    obtain ⟨T,hT,he⟩ := onto w hw
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩,he⟩
  · intro T _
    rw [major_encodeRow]

end ForestBallot

namespace ForestGaussian
open Polynomial
noncomputable section

def W (k : ℕ) : ℂ[X] := X^k-1

open OMA.S_mo_424601
open private qChoose qInteger from OMAStatements.S_mo_424601

lemma raise_power (m k : ℕ) (h : k ≤ m) :
    W (m+1-k)*qChoose (m+1) k=W (m+1)*qChoose m k := by
  simp only [W,←qInteger_geom,mul_assoc,choose_raise_left m k h]

lemma same_row (m k : ℕ) (h : k+1 ≤ m) :
    qInteger (m-k)*qChoose m k=qInteger (k+1)*qChoose m (k+1) := by
  let u := m-(k+1)
  have a : u+1=m-k := by dsimp [u];omega
  have b : u+1+k=m := by dsimp [u];omega
  have c : u+(k+1)=m := by dsimp [u];omega
  simpa only [G,b,c,a,Nat.sub_add_cancel (show k ≤ m by omega)] using (g_raise_left u k).trans (g_raise_right u k).symm

lemma same_power (m k : ℕ) (h : k+1 ≤ m) :
    W (m-k)*qChoose m k=W (k+1)*qChoose m (k+1) := by
  simp only [W,←qInteger_geom,mul_assoc,same_row m k h]

def corrected (n : ℕ) := if 2 ≤ n then qChoose (3*n) (n-2) else 0
def forest (n : ℕ) := qChoose (3*n+1) n-X^(n+2)*qChoose (3*n+1) (n-1)

lemma quotient_identity (n : ℕ) (hn : 0<n) :
    qInteger (2*n+2)*forest n=qInteger (n+2)*qChoose (3*n+1) n := by
  have h := same_row (3*n+1) (n-1) (by omega)
  rw [show 3*n+1-(n-1)=2*n+2 by omega,show n-1+1=n by omega] at h
  have sum := qInteger_add (n+2) n
  rw [show n+2+n=2*n+2 by omega] at sum
  dsimp [forest]
  calc
    _ = qInteger (2*n+2)*qChoose (3*n+1) n -
          X^(n+2)*(qInteger (2*n+2)*qChoose (3*n+1) (n-1)) := by ring
    _ = _ := by rw [h,sum];ring

lemma corrected_weight (n : ℕ) (hn : 0<n) :
    W (2*n+1)*W (2*n+2)*corrected n = W n * W (n-1)*qChoose (3*n) n := by
  by_cases h : 2 ≤ n
  · have h1 := same_power (3*n) (n-1) (by omega)
    have h2 := same_power (3*n) (n-2) (by omega)
    rw [show 3*n-(n-1)=2*n+1 by omega,show n-1+1=n by omega] at h1
    rw [show 3*n-(n-2)=2*n+2 by omega,show n-2+1=n-1 by omega] at h2
    simp only [corrected,if_pos h]
    rw [mul_assoc,h2,mul_left_comm,h1];ring
  · have e : n=1 := by omega
    subst n; simp [W,corrected]

lemma forest_weight (n : ℕ) (hn : 0<n) :
    W (2*n+1)*W (2*n+2)*forest n = W (3*n+1)*W (n+2)*qChoose (3*n) n := by
  have h := congrArg (fun P : ℂ[X] => (X-1)*P) (quotient_identity n hn)
  simp only [←mul_assoc,qInteger_geom] at h
  change W (2*n+2)*forest n = W (n+2)*qChoose (3*n+1) n at h
  have r := raise_power (3*n) n (by omega)
  rw [show 3*n+1-n=2*n+1 by omega] at r
  rw [mul_assoc,h,mul_left_comm,r];ring

lemma exponents (q : ℂ[X]) (n : ℕ) (hn : 0<n) :
    (q^(2*n+1)-1)*(q^(2*n+2)-1) - (q^n-1)*(q^(n-1)-1) -
    (q^(3*n+1)-1)*(q^(n+2)-1) = (q^(n-1)-1)*(q^n-1)*(q^(n+2)-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.mul_add,Nat.mul_one,
    Nat.mul_comm 2 k,Nat.mul_comm 3 k,pow_add,pow_mul,pow_one]
  ring

theorem factorization (n : ℕ) (hn : 0<n) :
    W (2*n+1)*W (2*n+2)*(qChoose (3*n) n-corrected n-forest n)=
      qChoose (3*n) n*W (n-1)*W n*W (n+2) := by
  have h := exponents (X : ℂ[X]) n hn
  change W (2*n+1)*W (2*n+2)-W n*W (n-1)-W (3*n+1)*W (n+2) =
    W (n-1)*W n*W (n+2) at h
  rw [mul_sub,mul_sub,corrected_weight n hn,forest_weight n hn]
  linear_combination (qChoose (3*n) n)*h

end
end ForestGaussian


/-! Algebraic cancellation for the root-of-unity identity in MathOverflow 424601. -/
namespace ForestCyclicSieving

open Polynomial

private def dividesIndicator (d k : ℕ) : ℕ := if d ∣ k then 1 else 0

private theorem vanishing_count (n d : ℕ) (hn : 2 ≤ n) (hd : d ∣ n ∨ d ∣ n+2) :
    dividesIndicator d (2*n+1) + dividesIndicator d (2*n+2) <
      dividesIndicator d (n-1) + dividesIndicator d n + dividesIndicator d (n+2) := by
  by_cases h : d = 1
  · simp [h, dividesIndicator]
  have one_false : ¬ d ∣ 1 := by simpa using h
  have f₁ : d ∣ n → ¬ d ∣ 2*n+1 := by
    intro h₁ h₂
    apply one_false
    simpa using Nat.dvd_sub h₂ (dvd_mul_of_dvd_right h₁ 2)
  have f₂ : d ∣ n → d ∣ 2*n+2 → d ∣ n+2 := by
    intro h₁ h₂
    have ha := Nat.dvd_sub h₂ (dvd_mul_of_dvd_right h₁ 2)
    exact dvd_add h₁ (by simpa using ha)
  have f₃ : d ∣ n+2 → d ∣ 2*n+1 → d ∣ n-1 := by
    intro h₁ h₂
    have ha := Nat.dvd_sub (dvd_mul_of_dvd_right h₁ 2) h₂
    have hthree : d ∣ 3 := by
      convert ha using 1
      omega
    have hb := Nat.dvd_sub h₁ hthree
    convert hb using 1
    omega
  have f₄ : d ∣ n+2 → d ∣ 2*n+2 → d ∣ n := by
    intro h₁ h₂
    have ha := Nat.dvd_sub (dvd_mul_of_dvd_right h₁ 2) h₂
    have htwo : d ∣ 2 := by
      convert ha using 1
      omega
    simpa using Nat.dvd_sub h₁ htwo
  have separate : d ∣ 2*n+1 → ¬ d ∣ 2*n+2 := by
    intro h₁ h₂
    apply one_false
    have hb := Nat.dvd_sub h₂ h₁
    convert hb using 1
    omega
  unfold dividesIndicator
  split_ifs <;> omega

private noncomputable def unityPolynomial (n : ℕ) : ℂ[X] := X^n - 1

private theorem unityPolynomial_ne_zero {n : ℕ} (hn : 0 < n) : unityPolynomial n ≠ 0 := by
  simpa [unityPolynomial] using (X_pow_sub_C_ne_zero hn (1:ℂ))

private theorem unityPolynomial_multiplicity {n : ℕ} (hn : 0 < n) (z : ℂ) :
    rootMultiplicity z (unityPolynomial n) = dividesIndicator (orderOf z) n := by
  have hsep : (unityPolynomial n).Separable := by
    simpa [unityPolynomial] using
      (separable_X_pow_sub_C (n := n) (1:ℂ) (by exact_mod_cast hn.ne') one_ne_zero)
  have hroot : (unityPolynomial n).IsRoot z ↔ z^n = 1 := by
    simp [unityPolynomial, Polynomial.IsRoot, sub_eq_zero]
  by_cases h : orderOf z ∣ n
  · have hpos := (rootMultiplicity_pos (unityPolynomial_ne_zero hn)).2
      (hroot.2 (orderOf_dvd_iff_pow_eq_one.1 h))
    have hle := rootMultiplicity_le_one_of_separable hsep z
    simp [dividesIndicator, h]
    omega
  · simp [dividesIndicator, h, rootMultiplicity_eq_zero
      (show ¬ (unityPolynomial n).IsRoot z from fun hz => h (orderOf_dvd_iff_pow_eq_one.2 (hroot.1 hz)))]

private theorem mult_of_mul {P Q : ℂ[X]} (z : ℂ) (hp : P ≠ 0) (hq : Q ≠ 0) :
    rootMultiplicity z (P*Q) = rootMultiplicity z P + rootMultiplicity z Q :=
  rootMultiplicity_mul (mul_ne_zero hp hq)

/-- A polynomial identity, with all denominators cleared, implies the required equality
at every nth and (n+2)th root of unity, including the roots where the quotient has a removable
singularity. B, Y and F will be the central Gaussian binomial, tableau and forest polynomials. -/
theorem evaluate_at_roots (n : ℕ) (hn : 0 < n) (B Y F : ℂ[X])
    (H : (X^(2*n+1)-1)*(X^(2*n+2)-1)*(Y-F)
      = B*(X^(n-1)-1)*(X^n-1)*(X^(n+2)-1)) (z : ℂ) (hz : z^n=1 ∨ z^(n+2)=1) :
    Y.eval z = F.eval z := by
  change unityPolynomial (2*n+1) * unityPolynomial (2*n+2) * (Y-F)
      = B * unityPolynomial (n-1) * unityPolynomial n * unityPolynomial (n+2) at H
  have h₁ := unityPolynomial_ne_zero (n := 2*n+1) (by omega)
  have h₂ := unityPolynomial_ne_zero (n := 2*n+2) (by omega)
  by_cases hY : Y-F = 0
  · simp [sub_eq_zero.mp hY]
  have hL := mul_ne_zero (mul_ne_zero h₁ h₂) hY
  have hR := H ▸ hL
  have hB := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hR).1).1).1
  have hP := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hR).1).1
  have hQ := (mul_ne_zero_iff.mp hR).1
  have hn' : 2 ≤ n := by
    by_contra h
    have he : n = 1 := by omega
    simp [he, unityPolynomial] at hR
  have hsmall := unityPolynomial_ne_zero (n := n-1) (by omega)
  have hmid := unityPolynomial_ne_zero hn
  have hlast := unityPolynomial_ne_zero (n := n+2) (by omega)
  have heq := congrArg (rootMultiplicity z) H
  rw [mult_of_mul z (mul_ne_zero h₁ h₂) hY, mult_of_mul z h₁ h₂,
    mult_of_mul z hQ hlast, mult_of_mul z hP hmid, mult_of_mul z hB hsmall,
    unityPolynomial_multiplicity (by omega), unityPolynomial_multiplicity (by omega),
    unityPolynomial_multiplicity (by omega), unityPolynomial_multiplicity hn,
    unityPolynomial_multiplicity (by omega)] at heq
  have count := vanishing_count n (orderOf z) hn'
    (hz.imp orderOf_dvd_iff_pow_eq_one.2 orderOf_dvd_iff_pow_eq_one.2)
  have hpos : 0 < rootMultiplicity z (Y-F) := by omega
  have hr := (rootMultiplicity_pos hY).1 hpos
  simpa [Polynomial.IsRoot, sub_eq_zero] using hr



end ForestCyclicSieving


open Polynomial
open OMA.S_mo_424601
open private tableauPolynomial qChoose from OMAStatements.S_mo_424601

theorem OMA.solution : type_of% @OMA.S_mo_424601.main := by
  intro n hn
  have htableau := ForestBallot.tableau_polynomial_of_words n
    (fun T h => ForestBallot.encodeRow_mem_words T h) (ForestBallot.encodeRow_surjective n)
  refine ⟨ForestGaussian.forest n, ForestGaussian.quotient_identity n hn, ?_⟩
  apply ForestCyclicSieving.evaluate_at_roots n hn (qChoose (3*n) n)
  rw [htableau]
  exact ForestGaussian.factorization n hn
