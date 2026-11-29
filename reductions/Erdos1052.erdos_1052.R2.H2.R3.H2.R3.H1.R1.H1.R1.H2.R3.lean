import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1

/-!
# Direct seed bounds for every prime-square normalized charge

Factor out the ordinary primes forced by the fixed odd core and the permanent source 5.
Write X and 5d for the reduced numerator and denominator. A balanced exponent a=2m,
with m odd, gives two disjoint sets of ordinary primes associated with the two
Gaussian factors of 4^m+1. At a sufficiently large index their charges are e and d/e,
both proper divisors. If d=p² then both charges equal p.

A pair of exact finite tree searches excludes the limiting abundance ratios 5/4
and 5/8 for the two disjoint pure subforests. This excludes primes p at least 10^17.
For smaller p, the same trees test each dyadic scale and leave 60 and 142 possible
prime charges respectively. The charged one-sided tests exclude all 202 possibilities.
The certificates for classification, finite interval arithmetic, and every continued
tree node are checked in the kernel.

Consequently a ≤ 4 max(80,clog₂(32d²))−2 whenever d is the square of a prime.
The eligible direct primes number at most one tenth of this bound, rounded down.
The original mixed core 5⁴·173² and its extensions by v with all prime factors
at least max(314,40Ω(v)) admit no such balance at any twice-odd exponent.
The two remaining hypotheses count the direct seeds for distinct prime component
charges, or for a split having a composite component charge.

Source credits: the original direct-supplier reduction is by agentcarlosian (PR 65941).
The Gaussian factor identities follow vidinsky and futurum-dev (PR 65946). The
charged forest construction uses adammcarter and VestigeClub (PR 46557). The
unitary-product factorization is due to Denyven (PR 45259).
-/

namespace Erdos1052.AurifeuilleTower




lemma cast_F (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n - 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

lemma cast_G (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n + 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

/-- Norms preserve divisibility in the Gaussian integers. -/
lemma norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

theorem factor_dvd {n m : ℕ} (h : n ∣ m) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) :=
  norm_dvd (dvd_pow_sub_one_of_dvd h)

theorem other_factor_dvd (n k : ℕ) (hk : Odd k) : (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^(n * k)+1).norm.natAbs) := by
  apply norm_dvd
  simpa [pow_mul] using hk.add_dvd_pow_add_pow ((⟨1,1⟩ : GaussianInt) ^ n) (1 : GaussianInt)

theorem factor_pair {n : ℕ} (hn : Odd n) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) = 4 ^ n + 1 := by
  obtain ⟨k, hk⟩ := hn
  have hshape : n = 2 * k + 1 := by omega
  have h4 : (⟨1,1⟩ : GaussianInt) ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
  have h2 : (⟨1,1⟩ : GaussianInt) ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
  have hprod : ((⟨1,1⟩ : GaussianInt) ^ n - 1) * ((⟨1,1⟩ : GaussianInt) ^ n + 1) = (⟨1,1⟩ : GaussianInt) ^ (4 * k) * (⟨1,1⟩ : GaussianInt) ^ 2 - 1 := by
    rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
    ring
  apply Int.ofNat_injective
  change (((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
  rw [hshape, pow_add, pow_mul]
  simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
  ring_nf
  rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
  have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
    change (((-4 : ℤ) : GaussianInt)^k).re = _
    rw [← Int.cast_pow, Zsqrtd.re_intCast]
  have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
    change (((-4 : ℤ) : GaussianInt)^k).im = _
    rw [← Int.cast_pow, Zsqrtd.im_intCast]
  rw [hreal, himag]
  ring

private lemma coordinates_of_odd_power (j : ℕ) :
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = -(2 : ℤ)^j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
      show (⟨1,1⟩ : GaussianInt)^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
    simp only [mul_zero, neg_one_mul, zero_add, add_zero]
    rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp

/-- The two coherent Gaussian factors have the two opposite deviations from 2^m+1. -/
theorem opposite_deviations {m j : ℕ} (e : m=2*j+1) :
    ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) = 2^m+1+2^(j+1)) ∨
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) = 2^m+1+2^(j+1)) := by
  let x := (⟨1,1⟩ : GaussianInt)^m
  have hn : x.norm = (2:ℤ)^m := by
    change (Zsqrtd.normMonoidHom ((⟨1,1⟩ : GaussianInt)^m)) = _
    rw [map_pow, show Zsqrtd.normMonoidHom (⟨1,1⟩ : GaussianInt) = 2 by decide]
  have hf : ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) : ℤ) = x.norm + 1 - 2*x.re := by
    rw [cast_F]; change (x-1).norm = _
    simp [Zsqrtd.norm]
    ring
  have hg : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) : ℤ) = x.norm + 1 + 2*x.re := by
    rw [cast_G]; change (x+1).norm = _
    simp [Zsqrtd.norm]
    ring
  have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
    dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
  rw [hn] at hf hg
  push_cast at hf hg
  rcases signs with h | h
  · left; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith
  · right; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith

end Erdos1052.AurifeuilleTower

namespace OMA.GaussianWeight
open Finset
theorem rounding_majorant (l : List ℕ) : l.prod ≤ 2^(l.map (Nat.clog 2)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) p) ih

section

variable {w : ℕ → ℕ}

theorem weight_mul (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x*y) = w x + w y := by
  rw [shape, shape, shape]
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map (Nat.clog 2)).sum_eq

theorem weight_prime (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {p : ℕ} (hp : p.Prime) : w p = Nat.clog 2 p := by
  simp [shape, Nat.primeFactorsList_prime hp]

theorem le_weight_power (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {n : ℕ} (hn : n ≠ 0) : n ≤ 2^(w n) := by
  rw [shape]
  simpa [Nat.prod_primeFactorsList hn] using rounding_majorant n.primeFactorsList

theorem shift_bound (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (p : ℕ) : Nat.clog 2 p ≤ w (1+p) :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((by omega : p ≤ 1+p).trans (le_weight_power shape (by omega)))

theorem weight_prod (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [shape]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (mem_insert_of_mem hq)
    rw [prod_insert h, sum_insert h, weight_mul shape (hn p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hS), ih hS]

theorem weight_two_pow (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (a : ℕ) : w (2^a) = a := by
  induction a with
  | zero => simp [shape]
  | succ a ih =>
    rw [pow_succ, weight_mul shape (by positivity) (by decide), ih, weight_prime shape Nat.prime_two]
    rfl

theorem weight_balance (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w (2^a+1) + w V + (∑ p ∈ S, w (1+p)) = a+1+w c+(∑ p ∈ S, Nat.clog 2 p) := by
  have h := congrArg w bal
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hQ : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [weight_mul shape (x := (2^a+1)*V) (mul_ne_zero (by positivity) hV) hQ,
      weight_mul shape (x := 2^a+1) (by positivity) hV, weight_mul shape (x := 2^(a+1)*c) (mul_ne_zero (by positivity) hc) hP,
      weight_mul shape (x := 2^(a+1)) (by positivity) hc, weight_two_pow shape,
      weight_prod shape S (fun p => 1+p) (fun _ _ => by omega),
      weight_prod shape S (fun p => p) (fun p h => (hp p h).ne_zero)] at h
  have primes : (∑ p ∈ S, w p) = ∑ p ∈ S, Nat.clog 2 p :=
    sum_congr rfl (fun p hs => weight_prime shape (hp p hs))
  omega

end
end OMA.GaussianWeight

namespace OMA.GaussianWeight
open Finset
open Erdos1052.AurifeuilleTower


private theorem major (n : ℕ) (hn : n≠0) : n ≤ 2^((n.primeFactorsList.map (Nat.clog 2)).sum) := le_weight_power (fun _ => rfl) hn
/-- A dyadic majorant of a lower Aurifeuillean conjugate is sharp only
at a prime. The deficit `delta` satisfies `delta² = 2*D−1`. Every prime
divisor of `D` is 1 modulo 4 and therefore misses its next dyadic power
by at least three. -/
theorem prime_of_square_deficit {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (sq : delta^2+1=2*D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t ∣ D := Nat.minFac_dvd _
  have t2 : t≠2 := by
    intro h
    exact (Nat.not_even_iff_odd.mpr oddD) (even_iff_two_dvd.mpr (h ▸ div))
  have ot := Nat.odd_iff.mp (pt.odd_of_ne_two t2)
  have hdiv : t∣delta^2+1 := sq ▸ div.mul_left 2
  let : Fact t.Prime := ⟨pt⟩
  have modr : t%4≠3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=t) (y:=(delta:ZMod t)) (by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h
    linear_combination h)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have etwo : 2≤e := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0<2) (show e≤1 by omega)
    norm_num at small
    have lower := pt.two_le
    omega
  have fits : t+3 ≤ 2^e := by
    have binary : 4∣2^e := by
      change (2:ℕ)^2 ∣ 2^e
      exact pow_dvd_pow 2 etwo
    omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum = e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have gap := Nat.mul_le_mul fits (major k kpos.ne')
  have small : 3*k ≤ delta := by nlinarith only [gap,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  have mulhi := Nat.mul_le_mul_right k tk
  have squares := Nat.mul_le_mul small small
  nlinarith only [sq,hk,squares,mulhi,kpos]

theorem lower_conjugate_prime {j m D : ℕ} (hj : 0<j) (idx : m=2*j+1)
    (low : D+2^(j+1)=2^m+1) (wd : (D.primeFactorsList.map (Nat.clog 2)).sum ≤ m) : D.Prime := by
  let x : ℕ := 2^j
  have big : 2≤x := Nat.le_self_pow hj.ne' 2
  have power : 2^m=2*x^2 := by
    rw [idx,pow_succ,Nat.mul_comm 2 j,pow_mul]; ring
  have shape : D+2*x=2*x^2+1 := by simpa [power,pow_succ,x,Nat.mul_comm] using low
  let delta := 2*x-1
  have dl : delta+1=2*x := by dsimp [delta]; omega
  have nontriv : 1<D := by nlinarith only [shape,big,Nat.mul_le_mul_left x big]
  have parity : Odd D := Nat.odd_iff.mpr (by omega)
  apply prime_of_square_deficit nontriv parity (M:=m) (delta:=delta) (by omega) _ wd
  have h := congrArg (fun z : ℕ => z^2) dl
  nlinarith only [h,shape,dl]

/-- A nontrivial odd integer within a square-root gap below a dyadic
power can have additive ceiling weight at most that exponent only if prime. -/
theorem prime_near_dyadic {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (gap : delta^2<D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t∣D := Nat.minFac_dvd _
  have oddt := Nat.odd_iff.mp (oddD.of_dvd_nat div)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have posE : 0<e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at major_t
    have low := pt.two_le
    omega
  have evenpow : 2∣2^e := dvd_pow_self _ posE.ne'
  have fits : t+1 ≤ 2^e := by omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum=e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have lower := Nat.mul_le_mul fits (major k kpos.ne')
  have kd : k≤delta := by nlinarith only [lower,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  nlinarith only [Nat.mul_le_mul kd kd,Nat.mul_le_mul_right k tk,hk,gap]


end OMA.GaussianWeight

namespace Erdos1052.GaussianChainObstruction

/-- The Φ₆ factor in Φ₆(y⁵) is proper when y is a nontrivial power of two.
We use the polynomial expressions after translating y by one so that all
coefficients are natural numbers. -/
theorem multiple_of_five {l : ℕ} (hl : 5≤l) (hd : 5∣l) :
    ¬(2^l*(2^l-1)+1).Prime := by
  obtain ⟨k,hk⟩ := hd
  have kpos : 1≤k := by omega
  let t := 2^k-1
  have tk : 2^k=t+1 := by dsimp [t]; have := Nat.two_pow_pos k; omega
  have tpos : 1≤t := by have := Nat.pow_le_pow_right (by decide : 0<2) kpos; omega
  have powl : 2^l=(t+1)^5 := by rw [hk,Nat.mul_comm 5 k,pow_mul,tk]
  have subl : 2^l-1=t^5+5*t^4+10*t^3+10*t^2+5*t := by
    have h : 2^l=(t^5+5*t^4+10*t^3+10*t^2+5*t)+1 := by rw [powl]; ring
    omega
  let f := t^2+t+1
  let g := t^8+9*t^7+35*t^6+76*t^5+99*t^4+76*t^3+30*t^2+4*t+1
  have fac : 2^l*(2^l-1)+1=f*g := by rw [subl,powl]; dsimp [f,g]; ring
  have hf : 2≤f := by dsimp [f]; omega
  have hg : 1<g := by dsimp [g]; omega
  apply Nat.not_prime_of_dvd_of_lt (m:=f)
  · exact ⟨g,fac⟩
  · exact hf
  · rw [fac]; simpa using Nat.mul_lt_mul_of_pos_left hg (by omega : 0<f)

/-- The ten possible powers of 2 modulo 11 reach every nonzero residue.
Outside exponent 0 modulo 10 this supplies a composite term by u=10. -/
theorem eleven_witness {l : ℕ} (hl : 10≤l) (hn : ¬10∣l) :
    ∃ u : ℕ, 1≤u ∧ u≤10 ∧ 11∣2^u*(2^l-1)+1 ∧ 11<2^u*(2^l-1)+1 := by
  have table : ∀ r : Fin 10, r.val≠0 → ∃ u : Fin 11, 1≤u.val ∧
      (2:ZMod 11)^u.val*((2:ZMod 11)^r.val-1)+1=0 := by decide
  have eqmod : (2:ZMod 11)^l=(2:ZMod 11)^(l%10) := by
    calc
      _ = (2:ZMod 11)^(l%10+10*(l/10)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
  obtain ⟨u,up,uz⟩ := table ⟨l%10,Nat.mod_lt _ (by decide)⟩
    (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have divisor : 11∣2^u.val*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 11).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,eqmod]
    exact uz
  have sl : 2^10 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have growth := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos u.val)
  exact ⟨u.val,up,by have := u.isLt; omega,divisor,by norm_num at sl; omega⟩

theorem chain_obstruction {l : ℕ} (hl : 10≤l) :
    ∃ u : ℕ, 1≤u ∧ u≤l+1 ∧ ¬(2^u*(2^l-1)+1).Prime := by
  by_cases h : 10∣l
  · exact ⟨l,by omega,by omega,multiple_of_five (by omega) ((by decide : 5∣10).trans h)⟩
  obtain ⟨u,up,ub,div,big⟩ := eleven_witness hl h
  exact ⟨u,up,by omega,Nat.not_prime_of_dvd_of_lt div (by decide) big⟩

set_option maxRecDepth 8192 in
/-- The full chain consists of primes exactly when l=1, when it is 3,5. -/
theorem all_prime_iff {l : ℕ} :
    (∀ u : ℕ, 1≤u → u≤l+1 → (2^u*(2^l-1)+1).Prime) ↔ l=1 := by
  constructor
  · intro all
    by_contra ne
    by_cases hl : 10≤l
    · obtain ⟨u,lo,hi,comp⟩ := chain_obstruction hl
      exact comp (all u lo hi)
    let pick (j : Fin 10) : ℕ := if j.val=2 ∨ j.val=4 then 3 else if j.val=6 then 2 else 1
    have table : ∀ j : Fin 10, j.val≠1 → 1≤pick j ∧ pick j≤j.val+1 ∧
        ¬(2^(pick j)*(2^j.val-1)+1).Prime := by decide
    obtain ⟨lo,hi,comp⟩ := table ⟨l,by omega⟩ ne
    exact comp (all _ lo hi)
  · rintro rfl u lo hi
    interval_cases u <;> decide

end Erdos1052.GaussianChainObstruction

namespace Erdos1052.GaussianChainObstruction

set_option maxRecDepth 8192 in
/-- Among the final six terms of the lower-conjugate chain, one is composite.
For odd l its penultimate term already has divisor 3. -/
theorem composite_near_top {l : ℕ} (hl : 2 ≤ l) :
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ l+1 ∧ l ≤ v+4 ∧ (Odd l → l ≤ v) ∧
      ¬(2^v*(2^l-1)+1).Prime := by
  by_cases small : l < 6
  · have tab : ∀ i : Fin 6, 2 ≤ i.val → ∃ v : Fin 7, 1 ≤ v.val ∧ v.val ≤ i.val+1 ∧
        i.val ≤ v.val+4 ∧ (Odd i.val → i.val ≤ v.val) ∧
        ¬(2^v.val*(2^i.val-1)+1).Prime := by decide
    obtain ⟨v,h⟩ := tab ⟨l,small⟩ hl
    exact ⟨v.val,h⟩
  by_cases twenty : 20 ∣ l
  · exact ⟨l,by omega,by omega,by omega,fun _ => le_rfl,
      multiple_of_five (by omega) ((by decide : 5∣20).trans twenty)⟩
  let k (r : ℕ) := if r%2=1 then 1 else if r=4 then 2 else if r=8 ∨ r=16 then 5 else 0
  let q (r : ℕ) := if r%2=1 then 3 else if r%4=2 then 5 else if r=12 then 41 else 11
  have tab : ∀ r : Fin 20, r.val≠0 → k r.val ≤ 5 ∧ 2 ≤ q r.val ∧ q r.val ≤ 41 ∧
      (r.val%2=1 → k r.val=1) ∧ (2 : ZMod (q r.val))^20=1 ∧
      (2 : ZMod (q r.val))^((r.val+21-k r.val)%20)*((2 : ZMod (q r.val))^r.val-1)+1=0 := by
    decide
  let r := l%20
  obtain ⟨kl,ql,qh,ko,period,zero⟩ := tab ⟨r,Nat.mod_lt _ (by decide)⟩
    (fun h => twenty (Nat.dvd_of_mod_eq_zero h))
  change k r ≤ 5 at kl
  change 2 ≤ q r at ql
  change q r ≤ 41 at qh
  change r%2=1 → k r=1 at ko
  let v := l+1-k r
  have vm : v%20=(r+21-k r)%20 := by dsimp [v,r] at *; omega
  have reduce (i : ℕ) : (2:ZMod (q r))^i=(2:ZMod (q r))^(i%20) := by
    calc
      _ = (2:ZMod (q r))^(i%20+20*(i/20)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  have dv : q r ∣ 2^v*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,reduce v,reduce l,vm]
    exact zero
  have pos : 2^6 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have lo := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos v)
  refine ⟨v,by simp only [v]; omega,by simp only [v]; omega,by simp only [v]; omega,?_,
    Nat.not_prime_of_dvd_of_lt dv ql (by norm_num at pos; omega)⟩
  intro odd
  have parity := Nat.odd_iff.mp odd
  have kr := ko (by dsimp [r]; omega)
  simp only [v]; omega

end Erdos1052.GaussianChainObstruction

namespace OMA.LocalChainDescent
open Finset
open OMA.GaussianWeight (prime_near_dyadic lower_conjugate_prime weight_mul weight_prime)

/-- A prime in the core occurs strictly above each known composite, provided the
lower conjugate and the shifted simple primes in this descending chain are tight. -/
theorem above_composite {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1))
    {v : ℕ} (vpos : 1≤v) (vle : v≤l+1) (comp : ¬(2^v*(2^l-1)+1).Prime) :
    ∃ p∈c.primeFactors, ∃ u, v<u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  classical
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  change ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1 at cap
  have xl : 4 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have start (u : ℕ) : 1 < R u := by
    dsimp [R]; nlinarith only [xl,Nat.one_le_pow u 2 (by decide),Nat.sub_add_cancel (by omega : 1≤2^l)]
  have delta (u : ℕ) : R u + (2^u-1) = 2^(l+u) := by
    have xu := Nat.sub_add_cancel (by omega : 1≤2^l)
    have yu := Nat.sub_add_cancel (Nat.one_le_pow u 2 (by decide))
    have h := congrArg (fun z : ℕ => 2^u*z) xu
    dsimp [R]
    rw [pow_add,Nat.mul_comm (2^l)]
    simp only [Nat.mul_add,Nat.mul_one] at h
    omega
  have root_pr : (R (l+1)).Prime := by
    apply lower_conjugate_prime (j:=l) (m:=2*l+1) (by omega) rfl _ cap
    have d := delta (l+1)
    rw [show l+(l+1)=2*l+1 by omega] at d
    have := Nat.one_le_pow (l+1) 2 (by decide)
    omega
  have odd (u : ℕ) (hu : 1≤u) : Odd (R u) := by
    apply Nat.odd_iff.mpr
    have h : 2∣2^u*(2^l-1) := (dvd_pow_self 2 (by omega : u≠0)).mul_right _
    dsimp [R]; omega
  have next (u : ℕ) : 1+R (u+1)=2*R u := by dsimp [R]; rw [pow_succ]; ring
  have vlt : v<l+1 := lt_of_le_of_ne vle (fun eq => comp (eq ▸ root_pr))
  by_contra missing
  have off (u : ℕ) (hu : v<u) (hv : u≤l+1) (pr : (R u).Prime) : ¬R u∣c := by
    intro hd
    exact missing ⟨R u,Nat.mem_primeFactors.mpr ⟨pr,hd,hc.ne'⟩,u,hu,hv,rfl⟩
  have rootS : R (l+1)∈S := by
    apply (entry root_pr (odd _ (by omega)) _).resolve_left (off _ (by omega) (by omega) root_pr)
    exact dvd_mul_right ..
  have chain (u : ℕ) (hu : v≤u) (hv : u≤l+1) :
      (R u).Prime ∧ (v<u → R u∈S) := by
    revert hu
    induction hv using Nat.decreasingInduction with
    | of_succ u h ih =>
      intro hu
      have prior := ih (by omega)
      have prS := prior.2 (by omega)
      have wshift := shift (u+1) (by omega) (by omega) prS
      rw [next,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by decide) (by have := start u; omega),
          weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) Nat.prime_two] at wshift
      have up : R (u+1) ≤ 2^(l+(u+1)) := by have := delta (u+1); omega
      have cp := Nat.clog_le_of_le_pow up
      have wc : ((R u).primeFactorsList.map (Nat.clog 2)).sum ≤ l+u := by
        change 1+((R u).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (R (u+1)) at wshift
        omega
      have lo := Nat.pow_le_pow_right (by decide : 0<2) (show u≤l by omega)
      have pos := Nat.one_le_pow u 2 (by decide)
      have gap : (2^u-1)^2<R u := by
        unfold R
        have hmul := Nat.mul_le_mul_left (2^u) (Nat.sub_le_sub_right lo 1)
        have hpred := Nat.sub_add_cancel pos
        nlinarith only [hmul,hpred]
      have pcur := prime_near_dyadic (start u) (odd _ (by omega)) (delta u).symm gap wc
      refine ⟨pcur,fun two => (entry pcur (odd _ (by omega)) ?_).resolve_left (off _ two (by omega) pcur)⟩
      apply dvd_mul_of_dvd_right _ _
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) prS)
      rw [next]; exact dvd_mul_left ..
    | self => exact fun _ => ⟨root_pr,fun _ => rootS⟩
  exact comp (chain v le_rfl vle).1

/-- The near-top obstruction in its local form. -/
theorem local_witness {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1)) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ l≤u+3 ∧ (Odd l → u=l+1) ∧ p=2^u*(2^l-1)+1 := by
  obtain ⟨v,lo,hi,gap,odd,comp⟩ := Erdos1052.GaussianChainObstruction.composite_near_top hl
  obtain ⟨p,hp,u,uv,ul,repr⟩ := above_composite hl hc entry cap shift lo hi comp
  exact ⟨p,hp,u,by omega,ul,by omega,fun o => by have := odd o; omega,repr⟩

theorem entry_of_product {k c z : ℕ} {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (pz : z.Prime) (oz : Odd z) (src : z∣2^k*c*(∏p∈S,p)) : z∣c ∨ z∈S := by
  rcases pz.dvd_mul.mp src with hd | hd
  · rcases pz.dvd_mul.mp hd with ht | ht
    · have hz := pz.dvd_of_dvd_pow ht
      have := (Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp hz
      exact False.elim ((Nat.not_even_iff_odd.mpr oz) (by rw [this]; decide))
    · exact Or.inl ht
  · obtain ⟨s,hs,dv⟩ := (pz.prime.dvd_finsetProd_iff _).mp hd
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq pz (prime s hs)).mp dv).symm ▸ hs)

/-- Local descent inside a full flat balance. -/
theorem flat_witness {l c U : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c) (prime : ∀p∈S,p.Prime)
    (flat : (2^(4*l+2)+1)*U*(∏p∈S,(1+p))=2^(4*l+2+1)*c*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  have pair : R (l+1)*(2^(2*l+1)+2^(l+1)+1)=2^(4*l+2)+1 := by
    have A : 2^(2*l+1) = 2*(2^l)^2 := by rw [pow_succ,pow_mul']; ring
    have B : 2^(4*l+2) = 4*(2^l)^4 := by rw [pow_add,pow_mul']; ring
    dsimp [R]
    rw [A,B,pow_succ 2 l]
    obtain ⟨y,hy⟩ : ∃ y : ℕ, 2^l=y+1 := ⟨2^l-1,by have := Nat.two_pow_pos l; omega⟩
    rw [hy]
    simp only [Nat.add_sub_cancel]
    ring
  have inc : R (l+1)∣(2^(4*l+2)+1)*U := dvd_mul_of_dvd_left (Dvd.intro _ pair) _
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z) (dv : z∣R (l+1)*(∏p∈S,(1+p))) : z∣c ∨ z∈S := by
    apply entry_of_product prime pz oz
    rw [←flat]; exact dv.trans (Nat.mul_dvd_mul inc (dvd_refl _))
  obtain ⟨p,hp,u,lo,hi,_,_,repr⟩ := local_witness hl hc entry cap (fun _ _ _ h => shift _ h)
  exact ⟨p,hp,u,lo,hi,repr⟩

/-- A closed simple-prime component with a single tight lower root cannot
balance a power of two after l=1. -/
theorem pure_impossible {l : ℕ} (hl : 2≤l) {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (flat : (2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))=2^(2*l+1)*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) : False := by
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z)
      (dv : z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))) : z∣1 ∨ z∈S := by
    apply entry_of_product prime pz oz
    rwa [mul_one,←flat]
  obtain ⟨p,hp,_⟩ := local_witness hl (by decide : 0<1) entry cap (fun _ _ _ h => shift _ h)
  simp at hp

end OMA.LocalChainDescent

namespace OMA.LayerBudget
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h


theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
theorem forest_leaves (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩


end OMA.LayerBudget



namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower

theorem gaussian_margins {m l : ℕ} (idx : m=2*l+1) (large : 6≤l) :
    31*2^m ≤ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ≤ 33*2^m := by
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hp : 64≤(2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) large
  have mul := Nat.mul_le_mul_left (2^(l+1)) hp
  rw [←split] at mul
  have pos : 1≤(2:ℕ)^(l+1) := Nat.one_le_pow _ _ (by decide)
  rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega

end OMA.ElevenComponent

namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower OMA.GaussianWeight

/-- The pure balance exhausts the rounding allowance of every shift. -/
theorem tight_pure_component {C m : ℕ} {T : Finset ℕ}
    (prime : ∀ q∈T,q.Prime) (close : 2^m<2*C)
    (eq : C*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) :
    (C.primeFactorsList.map (Nat.clog 2)).sum=m ∧ (∀q∈T, ((1+q).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 q) ∧
    (∀r, r.Prime → Odd r → r∣C*(∏q∈T,(q+1)) → r∈T) := by
  classical
  have cnz : C≠0 := by rintro rfl; simp at close
  have round := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz
  have amin : m≤(C.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (C.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ m)
    rw [pow_succ] at b
    omega
  have Qnz : (∏q∈T,(1+q))≠0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have Pnz : (∏q∈T,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q h => (prime q h).ne_zero)
  have h := congrArg (fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum) eq
  simp only [Nat.add_comm _ 1] at h
  rw [weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz Qnz,
      weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by positivity : 2^m≠0) Pnz,
      weight_two_pow (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>1+q) (fun q _=>by omega),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>q) (fun q h=>(prime q h).ne_zero)] at h
  have primes : (∑q∈T,(q.primeFactorsList.map (Nat.clog 2)).sum)=∑q∈T,Nat.clog 2 q :=
    Finset.sum_congr rfl (fun q h => weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (prime q h))
  rw [primes] at h
  have each (q : ℕ) := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) q
  have all := Finset.sum_le_sum (s:=T) (fun q _ => each q)
  refine ⟨by omega,?_,?_⟩
  · intro q hq
    rw [←Finset.add_sum_erase T (fun q=>((1+q).primeFactorsList.map (Nat.clog 2)).sum) hq,
        ←Finset.add_sum_erase T (fun q=>Nat.clog 2 q) hq] at h
    have e := each q
    have rest := Finset.sum_le_sum (s:=T.erase q) (fun q _=>each q)
    omega
  · intro r pr odd dvd
    rw [eq] at dvd
    rcases pr.dvd_mul.mp dvd with pow|p
    · have d := pr.dvd_of_dvd_pow pow
      have two := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d
      exact False.elim ((Nat.not_even_iff_odd.mpr odd) (two ▸ (by decide)))
    · obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp p
      exact ((Nat.prime_dvd_prime_iff_eq pr (prime q hq)).mp d).symm ▸ hq

end OMA.ElevenComponent

namespace OMA.GeneralComponent
open Finset OMA.LayerBudget OMA.GaussianWeight Erdos1052.AurifeuilleTower
theorem component_divisor {C D k c : ℕ} {P : Finset ℕ}
    (hc : 0<c) (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (balance : C*D*(∏q∈P,(q+1))=2^k*c*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ t d : ℕ, d ∣ c ∧
      C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) ∧
      C≤2^t*d ∧ 2^t*d*(∏q∈P,q)≤C*(∏q∈P,(q+1)) := by
  classical
  have pair q (h : q∈P) := And.intro (ordinary q h).1 (ordinary q h).2.1
  have kernel (q : ℕ) (pr : q.Prime) (dvd : q∣c) : q∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dvd,hc.ne'⟩
  obtain ⟨_,_,uni,sep,_,_,_,_⟩ := Generic.facts pair kernel balance
  have off (q : ℕ) (h : q∈P) : q∉c.primeFactors := fun pm => (ordinary q h).2.2 (Nat.dvd_of_mem_primeFactors pm)
  obtain ⟨T,sub,roots,edge,_,inc⟩ := component_set (P:=P) (C:=C) (S:=C) (D:=1) dvd_rfl
    (fun q h => uni q (pair q h).1 (pair q h).2 (off q h))
    (fun q h => sep q (pair q h).1 (pair q h).2 (off q h))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
  let X := C*(∏q∈T,(q+1))
  have occurs (q : ℕ) (hq : q∈P) : q∣X ↔ q∈T := by
    constructor
    · intro hd
      rcases (pair q hq).1.dvd_mul.mp hd with root|above
      · exact (roots q hq root).mpr root
      · obtain ⟨r,hr,d⟩ := ((pair q hq).1.prime.dvd_finsetProd_iff _).mp above
        exact (edge q hq r (sub hr) d).mpr hr
    · intro hq
      rcases inc q hq with root|⟨r,hr,d⟩
      · exact root.mul_right _
      · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
  obtain ⟨H,output⟩ := Finset.prod_primes_dvd X (fun q h => (pair q (sub h)).1.prime)
    (fun q h => (occurs q (sub h)).mpr h)
  have posT : 0<∏q∈T,q := Finset.prod_pos (fun q h => (pair q (sub h)).1.pos)
  have right : (∏q∈T,q)*(H*(D*(∏q∈P\T,(q+1)))) =
      (∏q∈T,q)*(2^k*c*(∏q∈P\T,q)) := by
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at balance
    change C*D*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))=
      2^k*c*((∏q∈P\T,q)*(∏q∈T,q)) at balance
    change C*(∏q∈T,(q+1))=(∏q∈T,q)*H at output
    calc _ = (C*(∏q∈T,(q+1)))*(D*(∏q∈P\T,(q+1))) := by rw [output]; ring
         _ = _ := by linear_combination balance
  have hdiv : H∣2^k*c*(∏q∈P\T,q) := ⟨_,(Nat.eq_of_mul_eq_mul_left posT right).symm⟩
  have cop : H.Coprime (∏q∈P\T,q) := Nat.Coprime.prod_right (fun q h => by
    obtain ⟨hp,nt⟩ := Finset.mem_sdiff.mp h
    exact ((pair q hp).1.coprime_iff_not_dvd.mpr fun d =>
      nt ((occurs q hp).mp (output ▸ d.mul_left _))).symm)
  obtain ⟨u,d,du,dd,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (cop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨t,_,rt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  rw [rt] at eq
  subst H
  have lower (A : Finset ℕ) : (∏q∈A,q) ≤ ∏q∈A,(q+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have coeq : C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) := by simpa only [Nat.mul_comm (∏q∈T,q)] using output
  refine ⟨T,sub,t,d,dd,coeq,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C (lower T)).trans coeq.le) posT
  · rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)]
    change 2^t*d*((∏q∈P\T,q)*(∏q∈T,q))≤C*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))
    calc _ = (∏q∈P\T,q)*(C*(∏q∈T,(q+1))) := by rw [coeq]; ring
         _ ≤ (∏q∈P\T,(q+1))*(C*(∏q∈T,(q+1))) := Nat.mul_le_mul_right _ (lower _)
         _ = _ := by ring

theorem no_lower {m l H t N d : ℕ} (idx : m=2*l+1) (dl : d≤l)
    (gap : 2^m+1≤H+2^(l+1)) (lo : H≤2^t*N) (small : N<2^d) : m<t+d := by
  by_contra! h
  let A := 2^(m-d)
  have prod : A*2^d=2^m := by dsimp [A]; rw [←pow_add]; congr 1; omega
  have shift : 2^(l+1)≤A := Nat.pow_le_pow_right (by decide) (by omega)
  have raised := Nat.mul_le_mul_left A (show N+1≤2^d by omega)
  rw [Nat.mul_add,Nat.mul_one,prod] at raised
  have lower := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<2) (by omega : t ≤ m-d))
  change 2^t*N ≤ A*N at lower
  omega

theorem F_pure_impossible {m l : ℕ} (idx : m=2*l+1) (lg : 6≤l) {T : Finset ℕ}
    (tp : ∀q∈T,q.Prime) (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) : False := by
  have lower := (OMA.ElevenComponent.gaussian_margins idx lg).1
  have pos_l := Nat.two_pow_pos l
  have zpos : 0<(2:ℕ)^m := by positivity
  obtain ⟨w,shift,_⟩ := OMA.ElevenComponent.tight_pure_component tp (by omega : 2^m<2*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) eq
  have major := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by omega : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≠0)
  rw [w] at major
  have sel : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)+2^(l+1)=2^m+1 := by rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hmul := congrArg (fun x : ℕ => 2^(l+1)*x) (Nat.sub_add_cancel (Nat.one_le_pow l 2 (by decide)))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have shape : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)=2^(l+1)*(2^l-1)+1 := by omega
  rw [shape,idx] at eq w
  exact OMA.LocalChainDescent.pure_impossible (by omega) tp (by simpa only [Nat.add_comm 1] using eq) w.le shift
end OMA.GeneralComponent

namespace OMA.GeneralDirectCap
open Finset
theorem unitary_ge {c : ℕ} (hc : 0<c) : c≤∏p∈c.primeFactors,(1+p^c.factorization p) := by
  calc c = ∏p∈c.primeFactors,p^c.factorization p := (Nat.prod_factorization_pow_eq_self hc.ne').symm
       _ ≤ _ := Finset.prod_le_prod' fun p _ => by omega


end OMA.GeneralDirectCap

/- Strip a fixed, checkable set of ordinary primes before estimating the
remaining core. The same certificate applies to every admissible exponent. -/
namespace OMA.ResidualClosure
open Finset

/-- Trace a missing prime upwards inside the finite certificate. Its largest
missing member is forced either by the fixed source or by a larger member. -/
theorem support {V U c k : ℕ} (hc : 0<c) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧
      (q∣V*U ∨ ∃r∈T,q<r ∧ q∣r+1)) : T⊆S := by
  classical
  have eq : (V*U)*1*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) := by simpa using flat
  obtain ⟨step,seed,_⟩ := OMA.LayerBudget.Generic.facts (N:=c.primeFactors) ord
    (fun p pp d=>Nat.mem_primeFactors.mpr ⟨pp,d,hc.ne'⟩) eq
  by_contra ns
  obtain ⟨r,rt,rs⟩ := Finset.not_subset.mp ns
  let B := T\S
  have bn : B.Nonempty := ⟨r,Finset.mem_sdiff.mpr ⟨rt,rs⟩⟩
  let q := B.max' bn
  have qm : q∈B := B.max'_mem bn
  obtain ⟨qt,qs⟩ := Finset.mem_sdiff.mp qm
  obtain ⟨qp,q2,off,source⟩ := cert q qt
  have qc : q∉c.primeFactors := fun h=>off (Nat.dvd_of_mem_primeFactors h)
  apply qs
  rcases source with d | ⟨y,yt,lt,d⟩
  · exact seed q qp q2 qc d
  · apply step q qp q2 qc y _ d
    by_contra ys
    exact lt.not_ge (B.le_max' y (Finset.mem_sdiff.mpr ⟨yt,ys⟩))

/-- Reduce the exact balance by the common divisor of the two fixed products.
The remaining ordinary primes avoid every prime of the reduced core. -/
theorem normalize {V k U c : ℕ} (hc : 0<c) (cu : c≤U) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (sub : T⊆S) :
    let N := U*(∏q∈T,(q+1))
    let D := c*(∏q∈T,q)
    let g := N.gcd D
    let X := N/g
    let h := D/g
    0<h ∧ h≤X ∧ (∀q∈S\T,q.Prime ∧ q≠2 ∧ ¬q∣h) ∧
      V*X*(∏q∈S\T,(q+1))=2^k*h*(∏q∈S\T,q) := by
  classical
  intro N D g X h
  have dp : 0<D := Nat.mul_pos hc (Finset.prod_pos (fun q t=>(ord q (sub t)).1.pos))
  have nd : D≤N := Nat.mul_le_mul cu (Finset.prod_le_prod' (fun q _=>Nat.le_succ q))
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ dp
  have gd : g∣D := Nat.gcd_dvd_right ..
  have gn : g∣N := Nat.gcd_dvd_left ..
  have dh : h*g=D := Nat.div_mul_cancel gd
  have nx : X*g=N := Nat.div_mul_cancel gn
  refine ⟨Nat.div_pos (Nat.le_of_dvd dp gd) gp,Nat.div_le_div_right nd,?_,?_⟩
  · intro q mem
    obtain ⟨qs,qt⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨pp,q2,qc⟩ := ord q qs
    refine ⟨pp,q2,fun div=>?_⟩
    have dd : q∣D := div.trans (dh ▸ dvd_mul_right h g)
    rcases pp.dvd_mul.mp dd with bad | d
    · exact qc bad
    · obtain ⟨r,rt,qr⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq pp (ord r (sub rt)).1).mp qr
      exact qt (eq ▸ rt)
  · apply Nat.eq_of_mul_eq_mul_right gp
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ=>q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ=>q)] at flat
    calc _ = V*(X*g)*(∏q∈S\T,(q+1)) := by ring
         _ = 2^k*(h*g)*(∏q∈S\T,q) := by rw [nx,dh]; dsimp [N,D]; linear_combination flat
         _ = _ := by ring


end OMA.ResidualClosure

/- Remove a known prefix and cancel its spent core and ordinary factors. -/
namespace OMA.MultiPrimePrefix
open Finset
theorem peel {d C t : ℕ} {Q P : Finset ℕ} (dp : 0<d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (sub : P⊆Q) :
    let W := ∏q∈P,(q+1)
    let A := P.filter (fun r=>∀q∈P,¬r∣q+1)
    let X := Q\P
    ∃C', C'*(∏q∈X,(q+1))=2^t*((d/d.gcd W)*(∏r∈A,r))*(∏q∈X,q) := by
  classical
  intro W A X
  let G := d.gcd W
  let Y := P\A
  let B := ∏r∈Y,r
  have ap : A⊆P := filter_subset ..
  have wp : W≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _=>by omega)
  have gp : 0<G := Nat.gcd_pos_of_pos_left W dp
  have bp : 0<B := prod_pos (fun r h=>(ord r (sub (mem_sdiff.mp h).1)).1.pos)
  have ys : Y⊆W.primeFactors := by
    intro r hr
    obtain ⟨rp,no⟩ := mem_sdiff.mp hr
    by_contra out
    apply no
    refine mem_filter.mpr ⟨rp,?_⟩
    intro q hq dv
    exact out (Nat.mem_primeFactors.mpr ⟨(ord r (sub rp)).1,dv.trans (dvd_prod_of_mem (fun n:ℕ=>n+1) hq),wp⟩)
  have bw : B∣W := (prod_dvd_prod_of_subset Y W.primeFactors id ys).trans W.prod_primeFactors_dvd
  have cop : Nat.Coprime G B := Nat.Coprime.prod_right (fun r h=>
    ((ord r (sub (mem_sdiff.mp h).1)).1.coprime_iff_not_dvd.mpr (fun dv=>(ord r (sub (mem_sdiff.mp h).1)).2.2
      (dv.trans (Nat.gcd_dvd_left d W)))).symm)
  obtain ⟨V,hV⟩ := cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right d W) bw
  refine ⟨C*V,?_⟩
  have splitw : (∏q∈X,(q+1))*W=(∏q∈Q,(q+1)) := prod_sdiff sub
  have splito : (∏q∈X,q)*(∏q∈P,q)=(∏q∈Q,q) := prod_sdiff sub
  have prodp : B*(∏r∈A,r)=(∏r∈P,r) := prod_sdiff ap
  have fd : d/G*G=d := Nat.div_mul_cancel (Nat.gcd_dvd_left d W)
  apply Nat.eq_of_mul_eq_mul_left (mul_pos gp bp)
  rw [←splitw,←splito,←prodp,hV] at flat
  calc
    _ = C*((∏q∈X,(q+1))*(G*B*V)) := by ring
    _ = _ := flat
    _ = _ := by nth_rw 1 [←fd]; ring
end OMA.MultiPrimePrefix


/- Enumerate the first remaining prime after a prefix. -/
namespace OMA.MultiPrimePrefix
open Finset
theorem next_form {d C t b q : ℕ} {Q P : Finset ℕ} (dp : 0<d)
    (ord : ∀r∈Q,r.Prime ∧ r≠2 ∧ ¬r∣d)
    (flat : C*(∏r∈Q,(r+1))=2^t*d*(∏r∈Q,r)) (pref : Q.filter (fun r=>r≤b)=P)
    (qm : q∈Q) (qb : b<q) (first : ∀y∈Q,b<y → q≤y) :
    let W := ∏r∈P,(r+1)
    let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
    ∃I∈A.powerset,∃δ,δ∣d/d.gcd W ∧ ∃j≤Nat.log 2 (q+1), q+1=2^j*δ*(∏r∈I,r) := by
  classical
  intro W A
  let X := Q\P
  let n := q+1
  let z := ordCompl[2] n
  let j := n.factorization 2
  let k := (d/d.gcd W)*(∏r∈A,r)
  have psub : P⊆Q := pref ▸ filter_subset ..
  have ap : A⊆P := filter_subset ..
  have xp : ∀r∈X,b<r := by
    intro r h; by_contra! le
    exact (mem_sdiff.mp h).2 (pref ▸ mem_filter.mpr ⟨(mem_sdiff.mp h).1,le⟩)
  have qx : q∈X := mem_sdiff.mpr ⟨qm,fun h=>by have := (mem_filter.mp (pref.symm ▸ h : q∈Q.filter (fun r=>r≤b))).2; omega⟩
  obtain ⟨V,bal⟩ := peel dp ord flat psub
  change V*(∏r∈X,(r+1))=2^t*k*(∏r∈X,r) at bal
  have np : n≠0 := by dsimp [n]; omega
  have zp : 0<z := Nat.ordCompl_pos 2 np
  have eq : 2^j*z=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have oo := Nat.odd_iff.mp ((ord q qm).1.odd_of_ne_two (ord q qm).2.1)
  have two : 2∣n := by dsimp [n]; omega
  have jp : 0<j := Nat.prime_two.factorization_pos_of_dvd np two
  have top : 2≤2^j := Nat.pow_le_pow_right (by decide : 0<2) jp
  have zz : z<q := by
    have := (Nat.mul_le_mul_right z top).trans_eq eq
    have := (ord q qm).1.one_lt; dsimp [n] at *; omega
  have cop : Nat.Coprime z ((2^t)*(∏r∈X,r)) :=
    ((Nat.coprime_ordCompl Nat.prime_two np).symm.pow_right t).mul_right (Nat.Coprime.prod_right (fun r h=>
      ((ord r (mem_sdiff.mp h).1).1.coprime_iff_not_dvd.mpr (fun dv=>by
        have := Nat.le_of_dvd zp dv; have := first r (mem_sdiff.mp h).1 (xp r h); omega)).symm))
  have divides := ((Nat.ordCompl_dvd n 2).trans (dvd_prod_of_mem (fun r:ℕ=>r+1) qx)).mul_left V
  rw [bal] at divides
  change z∣2^t*k*(∏r∈X,r) at divides
  have zk : z∣k := cop.dvd_of_dvd_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using divides)
  obtain ⟨δ,v,hd,hv,split⟩ := exists_dvd_and_dvd_of_dvd_mul zk
  have pr (r : ℕ) (h : r∈A) : r.Prime := (ord r (psub (ap h))).1
  have square : Squarefree (∏r∈A,r) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun r hr s hs ne=>?_) (fun r h=>(pr r h).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr r hr) (pr s hs)).mpr ne)
  have vin : v.primeFactors⊆A := by
    rw [←Nat.primeFactors_prod pr]
    exact Nat.primeFactors_mono hv (prod_ne_zero_iff.mpr (fun r h=>(pr r h).ne_zero))
  refine ⟨v.primeFactors,mem_powerset.mpr vin,δ,hd,j,Nat.le_log_of_pow_le (by decide)
    (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)),?_⟩
  rw [Nat.prod_primeFactors_of_squarefree (square.squarefree_of_dvd hv),mul_assoc,←split]
  exact eq.symm
end OMA.MultiPrimePrefix


/- Bound all large paths in a charged forest by the total remaining multiplicity. -/
namespace OMA.MultiPrimePrefix
open Finset OMA.LayerBudget

private theorem length_mul {a b : ℕ} (a0 : a≠0) (b0 : b≠0) :
    (a*b).primeFactorsList.length=a.primeFactorsList.length+b.primeFactorsList.length :=
  ArithmeticFunction.cardFactors_mul a0 b0

private theorem prime_product_length {α : Type*} {N : Finset α} {g : α→ℕ} (pr : ∀q∈N,(g q).Prime) :
    (∏q∈N,g q).primeFactorsList.length=N.card := by
  classical
  induction N using Finset.induction_on with
  | empty => simp
  | @insert x N h ih =>
    rw [prod_insert h,card_insert_of_notMem h]
    have xp := pr x (mem_insert_self ..)
    have np (q : α) (h : q∈N) := pr q (mem_insert_of_mem h)
    rw [length_mul xp.ne_zero (Finset.prod_ne_zero_iff.mpr (fun q h=>(np q h).ne_zero))]
    rw [Nat.primeFactorsList_prime xp,ih np]; simp [add_comm]

theorem large_tail {C t k B b : ℕ} {X : Finset ℕ} (kp : 0<k) (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B)
    (pr : ∀q∈X,q.Prime ∧ q≠2) (above : ∀q∈X,B<q)
    (unique : ∀r∈X,∀q∈X,∀s∈X,r∣q+1 → r∣s+1 → q=s)
    (flat : C*(∏q∈X,(q+1))=2^t*k*(∏q∈X,q)) :
    (∏q∈X,(1+1/(q:ℚ)))≤(((B:ℚ)+1)/((B:ℚ)-1))^k.primeFactorsList.length*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := X.filter (fun q=>g q∉X)
  let N := L.filter (fun q=>g q≠1)
  have lx : L⊆X := filter_subset ..
  have nl : N⊆L := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := path_bound g (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) _ X rfl
    (fun p hp=>(pr p hp).1.pos)
    (fun p hp hc=>by
      have le := two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1
      have := (pr _ hc).1.two_le; omega)
    (fun p hp q hq hc he=>unique _ hc p hp q hq (hg p).1 (he ▸ (hg q).1))
    (fun p hp=>one_add_le_B (pr p hp).1.two_le)
    (fun p hp hc=>B_step (pr _ hc).1.two_le
      (two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1))
  have leaf := leaf_bound odd b3 (L\N) (by
    intro q hq
    obtain ⟨ql,nq⟩ := mem_sdiff.mp hq
    have one : g q=1 := by by_contra ne; exact nq (mem_filter.mpr ⟨ql,ne⟩)
    exact ⟨(pr q (lx ql)).1,size.trans_lt (above q (lx ql)),
      two_pow_of_no_odd_prime (fun r rp n2 dv=>Finset.notMem_empty r ((hg q).2.1 one r rp n2 dv))⟩)
  have gp (q : ℕ) (hq : q∈N) : (g q).Prime ∧ g q≠2 ∧ g q∉X := by
    obtain ⟨ql,one⟩ := mem_filter.mp hq
    exact ⟨((hg q).2.2.1 one).1,((hg q).2.2.1 one).2.1,(mem_filter.mp ql).2⟩
  let V := ∏q∈N,g q
  have cop : Nat.Coprime V ((2^t)*(∏q∈X,q)) := Nat.Coprime.prod_left (fun q h=>
    (((Nat.coprime_primes (gp q h).1 Nat.prime_two).mpr (gp q h).2.1).pow_right t).mul_right
    (Nat.Coprime.prod_right (fun r hr=>(Nat.coprime_primes (gp q h).1 (pr r hr).1).mpr (fun e=>(gp q h).2.2 (e ▸ hr)))))
  have vcost : V∣∏q∈X,(q+1) := (Finset.prod_dvd_prod_of_dvd (s:=N) g (fun q:ℕ=>q+1) (fun q _=>(hg q).1)).trans
    (prod_dvd_prod_of_subset N X (fun q:ℕ=>q+1) (nl.trans lx))
  have rhs := vcost.mul_left C
  rw [flat] at rhs
  have vk : V∣k := cop.dvd_of_dvd_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using rhs)
  have vlen : V.primeFactorsList.length=N.card := prime_product_length (fun q h=>(gp q h).1)
  have count : N.card≤k.primeFactorsList.length := by
    obtain ⟨w,hw⟩ := vk
    have wp : w≠0 := by intro e; rw [hw,e,mul_zero] at kp; omega
    rw [hw,length_mul (prod_ne_zero_iff.mpr (fun q h=>(gp q h).1.ne_zero)) wp,
      vlen]
    omega
  have b2 : 2≤B := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤b)).trans size
  have base : 1≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := by
    have k : (2:ℚ)≤B := by exact_mod_cast b2
    apply (le_div_iff₀ (by linarith : (0:ℚ)<B-1)).mpr; linarith
  have pos (q : ℕ) (hq : q∈X) : 0≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := by
    have k : (1:ℚ)<q := by exact_mod_cast (pr q hq).1.one_lt
    exact div_nonneg (by positivity) (by linarith)
  have top : (∏q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q)≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^(k.primeFactorsList.length) := calc
    _ ≤ ∏_q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := prod_le_prod (fun q h=>pos q (lx (nl h)))
      (fun q h=>B_anti b2 (above q (lx (nl h))).le)
    _ = (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^N.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ base count
  have all : (∏q∈X,(1+1/(q:ℚ)))≤(fun k : ℕ=>(((B:ℚ)+1)/((B:ℚ)-1))^k*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) (k.primeFactorsList.length) := by
    apply path.trans
    rw [←prod_sdiff nl (f:=(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1))),mul_comm (∏_∈L\N,_)]
    exact mul_le_mul top leaf (prod_nonneg (fun q h=>pos q (lx (mem_sdiff.mp h).1)))
      (pow_nonneg (zero_le_one.trans base) _)
  exact all

/-- Finite-prefix tail with one slot for every unused ordinary child and
one slot for every residual prime factor counted with multiplicity. -/
theorem tail {d C t b B : ℕ} {Q : Finset ℕ} (dp : 0<d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B) :
    let P := Q.filter (fun r=>r≤B)
    let W := ∏r∈P,(r+1)
    let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
    (∏q∈Q,(1+1/(q:ℚ)))≤(∏q∈P,(1+1/(q:ℚ)))*
      ((((B:ℚ)+1)/((B:ℚ)-1))^((d/d.gcd W).primeFactorsList.length+A.card)*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) := by
  classical
  intro P W A
  let X := Q\P
  let v := d/d.gcd W
  let a := ∏r∈A,r
  let k := v*a
  have ps : P⊆Q := filter_subset ..
  have xs : X⊆Q := sdiff_subset
  have asub : A⊆P := filter_subset ..
  have gd : d.gcd W∣d := Nat.gcd_dvd_left ..
  have vp : v≠0 := by apply Nat.ne_of_gt; exact Nat.div_pos (Nat.le_of_dvd dp gd) (Nat.gcd_pos_of_pos_left W dp)
  have ap : a≠0 := prod_ne_zero_iff.mpr (fun r h=>(ord r (ps (asub h))).1.ne_zero)
  have kp : 0<k := Nat.pos_of_ne_zero (mul_ne_zero vp ap)
  have kl : k.primeFactorsList.length=v.primeFactorsList.length+A.card := by
    rw [length_mul vp ap,prime_product_length (fun r h=>(ord r (ps (asub h))).1)]
  have above (q : ℕ) (h : q∈X) : B<q := by
    obtain ⟨qs,no⟩ := mem_sdiff.mp h
    by_contra! le; exact no (mem_filter.mpr ⟨qs,le⟩)
  obtain ⟨V,bal⟩ := peel dp ord flat ps
  change V*(∏q∈X,(q+1))=2^t*k*(∏q∈X,q) at bal
  have pr q (h : q∈Q) := And.intro (ord q h).1 (ord q h).2.1
  have ker (r : ℕ) (rp : r.Prime) (rd : r∣d) : r∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,rd,dp.ne'⟩
  obtain ⟨_,_,uni,_,_,_,_,_⟩ := Generic.facts (V:=C) (K':=1) pr ker (by simpa using flat)
  have unique (r : ℕ) (hr : r∈X) := uni r (ord r (xs hr)).1 (ord r (xs hr)).2.1 (fun h=>(ord r (xs hr)).2.2 (Nat.dvd_of_mem_primeFactors h))
  have result := large_tail kp odd b3 size (fun q h=>pr q (xs h)) above (fun r hr q hq s hs=>unique r hr q (xs hq) s (xs hs)) bal
  rw [kl] at result
  rw [←prod_sdiff ps (f:=fun q : ℕ=>1+1/(q:ℚ)),mul_comm]
  exact mul_le_mul_of_nonneg_left result (prod_nonneg fun _ _=>by positivity)

end OMA.MultiPrimePrefix


/- Finite candidate checks for arbitrary charged forest components. -/
namespace OMA.MultiPrimePrefix
open Finset

/-- A computed bound forces a next prime. Enumerate divisors of the
remaining core and subsets of the ordinary roots still available. -/
theorem branch {d C t b B n J : ℕ} {Q P A F R : Finset ℕ} {rem : ℕ} {lo : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (pref : Q.filter (fun r=>r≤b)=P)
    (aEq : P.filter (fun r=>∀s∈P,¬r∣s+1)=A)
    (left : d/d.gcd (∏r∈P,(r+1))=rem) (rise : b≤B) (on : Odd n) (nmin : 3≤n) (cut : 2^n≤B)
    (jcap : Nat.log 2 (B+1)≤J)
    (small : (∏q∈P,(1+1/(q:ℚ)))*
      ((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo)
    (checked : ∀I∈A.powerset,∀δ∈rem.divisors,∀j∈range (J+1), let q := 2^j*δ*(∏r∈I,r)-1
      b<q → q≤B → q∉F → q∉R → ¬q.Prime) :
    ∃q∈R,Q.filter (fun r=>r≤q)=insert q P := by
  classical
  have non : (Q.filter (fun q=>b<q ∧ q≤B)).Nonempty := by
    by_contra! none
    have same : Q.filter (fun r=>r≤B)=P := by
      rw [←pref]; ext q
      simp only [Finset.mem_filter]
      constructor
      · intro h; refine ⟨h.1,?_⟩; by_contra! bq
        have hh : q∈Q.filter (fun q=>b<q ∧ q≤B) := mem_filter.mpr ⟨h.1,bq,h.2⟩
        rw [none] at hh; simp at hh
      · exact fun h=>⟨h.1,h.2.trans rise⟩
    have ub := tail dp ord flat on nmin cut
    dsimp only at ub
    rw [same,aEq,left] at ub
    exact (not_lt_of_ge (lower.trans ub)) small
  let q := (Q.filter (fun q=>b<q ∧ q≤B)).min' non
  obtain ⟨inQ,bq,qB⟩ := mem_filter.mp (Finset.min'_mem _ non)
  change q∈Q at inQ; change b<q at bq; change q≤B at qB
  have first (y : ℕ) (hy : y∈Q) (byy : b<y) : q≤y := by
    by_cases yB : y≤B
    · exact Finset.min'_le _ _ (mem_filter.mpr ⟨hy,byy,yB⟩)
    · omega
  obtain ⟨I,im,δ,dl,j,jl,shape⟩ := next_form dp ord flat pref inQ bq first
  have remp : 0<rem := left ▸ Nat.div_pos (Nat.le_of_dvd dp (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ dp)
  have mem : q∈R := by
    by_contra nmem
    rw [aEq] at im
    rw [left] at dl
    have jj := jl.trans ((Nat.log_mono_right (b:=2) (Nat.succ_le_succ qB)).trans jcap)
    have s : 2^j*δ*(∏r∈I,r)-1=q := by omega
    have ck := checked I im δ (Nat.mem_divisors.mpr ⟨dl,remp.ne'⟩) j (mem_range.mpr (by omega))
    dsimp only at ck; rw [s] at ck
    exact ck bq qB (off q inQ) nmem (ord q inQ).1
  refine ⟨q,mem,?_⟩
  rw [←pref]; ext y
  simp only [mem_filter,mem_insert]
  constructor
  · intro h
    by_cases yl : y≤b
    · exact Or.inr ⟨h.1,yl⟩
    · exact Or.inl (le_antisymm h.2 (first _ h.1 (by omega)))
  · rintro (rfl|h)
    · exact ⟨inQ,le_rfl⟩
    · exact ⟨h.1,by omega⟩
end OMA.MultiPrimePrefix


/- Stream checked prefix rows in preorder. Each row contains its cutoff
and its surviving children; the pending stack reconstructs the prefix. -/
namespace OMA.MultiPrimePrefix
open Finset

private theorem grow {P Q : Finset ℕ} (sub : P⊆Q) :
    (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

/-- A valid stream consumes every possible prefix. Finite composite
witnesses provide small kernel computations for large rejected candidates. -/
theorem table {d C t start : ℕ} {Q P₀ F Wits : Finset ℕ} {lo hi : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (upper : (∏q∈Q,(1+1/(q:ℚ)))≤hi)
    (initial : Q.filter (fun r=>r ≤ start)=P₀) (rows : List (ℕ×List ℕ)) :
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        let reject := decide (∃v∈Wits,1<v ∧ v<q ∧ q%v=0)
        decide (b<q → q≤B → q∉F → ¬q∣d → ab P*(1+1/(q:ℚ))≤hi → q∉row.2 →
          reject=true ∨ ¬q.Prime)
      let exps (I : Finset ℕ) (δ : ℕ) : Bool := (List.range (Nat.log 2 (B+1)+1)).all (test I δ)
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈rem.divisors,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    rows.foldlM step [(start,P₀)]=some [] → False := by
  intro ab check step
  let possible (z : ℕ×Finset ℕ) := Q.filter (fun r=>r≤z.1)=z.2
  have go (todo : List (ℕ×Finset ℕ)) (todoProof : ∃z∈todo,possible z)
      (cert : rows.foldlM step todo=some []) : False := by
    induction rows generalizing todo with
    | nil =>
      change some todo=some [] at cert
      have eq := Option.some.inj cert
      simp [eq] at todoProof
    | cons row rows ih =>
      cases todo with
      | nil => simp at todoProof
      | cons hd rest =>
        obtain ⟨b,P⟩ := hd
        by_cases high : hi<ab P
        · simp only [List.foldlM_cons,step,if_pos high] at cert
          apply ih rest ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            have sub : P⊆Q := hp ▸ filter_subset ..
            exact (not_lt_of_ge ((grow sub).trans upper) high).elim
          · exact ⟨z,hr,hp⟩
        by_cases good : check b P row=true
        · simp only [List.foldlM_cons,step,if_neg high,if_pos good] at cert
          apply ih (row.2.map (fun q=>(q,insert q P)) ++ rest) ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            let B := row.1
            let n := 2*((Nat.log 2 B-1)/2)+1
            let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
            let rem := d/d.gcd (∏r∈P,(r+1))
            simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at good
            obtain ⟨⟨rise,n3,cut,small⟩,ck⟩ := good
            let F' := F∪(Icc (b+1) B).filter (fun q=>q∣d ∨ hi<ab P*(1+1/(q:ℚ)))
            have ps : P⊆Q := hp ▸ filter_subset ..
            have off' (q : ℕ) (hq : q∈Q) : q∉F' := by
              intro hz
              rcases mem_union.mp hz with hf|hs
              · exact off _ hq hf
              obtain ⟨interval,hd|gt⟩:=mem_filter.mp hs
              · exact (ord q hq).2.2 hd
              · have fresh : q∉P := by
                  intro hm
                  have a := (mem_Icc.mp interval).1
                  have k := (mem_filter.mp (hp.symm ▸ hm : q∈Q.filter (fun r=>r≤b))).2
                  omega
                have u := (grow (insert_subset hq ps)).trans upper
                rw [prod_insert fresh,mul_comm] at u
                exact (not_lt_of_ge u) gt
            obtain ⟨q,mem,pref⟩ := branch (A:=A) (F:=F') (R:=row.2.toFinset) (n:=n) (rem:=rem)
              dp ord flat off' lower hp rfl rfl rise ⟨_,rfl⟩ n3 cut le_rfl small (by
                intro I hiI δ hδ j hj q bq qB no nmem
                have outside : q∉F := fun h=>no (mem_union_left _ h)
                have rest : ¬(q∣d ∨ hi<ab P*(1+1/(q:ℚ))) := fun h=>
                  no (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,qB⟩,h⟩))
                rcases ck I hiI δ hδ j (mem_range.mp hj) bq qB outside (fun h=>rest (Or.inl h))
                  (le_of_not_gt (fun h=>rest (Or.inr h))) (fun h=>nmem (List.mem_toFinset.mpr h)) with fact|np
                · obtain ⟨v,_,v1,vq,vd⟩:=fact
                  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero vd) v1 vq
                · exact np)
            exact ⟨(q,insert q P),List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_toFinset.mp mem,rfl⟩),pref⟩
          · exact ⟨z,List.mem_append_right _ hr,hp⟩
        · simp [List.foldlM_cons,step,high,good] at cert
  exact fun proof=>go _ ⟨_,List.mem_singleton_self _,initial⟩ proof
end OMA.MultiPrimePrefix


/- Uniform isolation of 5/4 for a forest with no remaining odd exceptional factors. -/
namespace OMA.ResidualGaussian
open Finset

theorem pure_quarter {C t : ℕ} {Q : Finset ℕ} (ord : ∀q∈Q,q.Prime ∧ q≠2)
    (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) :
    ¬ |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 := by
  intro close
  obtain ⟨lower,upper⟩:=abs_le.mp close
  have init : Q.filter (fun q=>q≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q mem
    obtain ⟨h,le⟩:=mem_filter.mp mem
    have low:=(ord q h).1.two_le
    have neq:=(ord q h).2
    omega
  apply OMA.MultiPrimePrefix.table (d:=1) (Wits:=({3,5,7,11,13,17,19,23,29,31}:Finset ℕ)) (F:=∅)
    (lo:=(12499/10000:ℚ)) (hi:=(12501/10000:ℚ)) (by decide)
    (fun q h=>⟨(ord q h).1,(ord q h).2,(ord q h).1.not_dvd_one⟩)
    (by simpa using flat) (by simp) (by linarith) (by linarith) init
    [(8,[7]),(32,[13,31]),(210,[103,127]),(512,[]),(655,[]),(118,[61]),(128,[127]),(216,[])] (by decide +kernel)
end OMA.ResidualGaussian


/- The forced closure and its reduced dyadic numerator depend only on the fixed odd core. -/
namespace OMA.ResidualClosure
open Finset

/-- Saturate the finite set of ordinary primes forced by a positive fixed source.
Every forcing chain starts at a divisor of the source and decreases strictly. -/
theorem saturate {M c : ℕ} (mp : 0<M) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣M ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
      (∀q, q.Prime → q≠2 → ¬q∣c → (q∣M ∨ ∃r∈T,q∣r+1) → q∈T) ∧
      (∀q∈T,q≤M) := by
  classical
  let cert (T : Finset ℕ) := ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣M ∨ ∃r∈T,q<r ∧ q∣r+1)
  let fam:=((range (M+1)).powerset).filter cert
  let T:=fam.biUnion id
  have small {P : Finset ℕ} (h : cert P) : P⊆range (M+1) := by
    intro q hq
    have ne : P.Nonempty:=⟨q,hq⟩
    let t:=P.max' ne
    have tm : t∈P:=P.max'_mem ne
    have le : q≤t:=P.le_max' _ hq
    rcases (h t tm).2.2.2 with div|⟨r,hr,lt,_⟩
    · exact mem_range.mpr (by have:=Nat.le_of_dvd mp div; omega)
    · exact (lt.not_ge (P.le_max' r hr)).elim
  have all {P : Finset ℕ} (h : cert P) : P⊆T :=
    subset_biUnion_of_mem id (mem_filter.mpr ⟨mem_powerset.mpr (small h),h⟩)
  have ct : cert T := by
    intro q hq
    obtain ⟨P,mem,h⟩:=mem_biUnion.mp hq
    have hp:= (mem_filter.mp mem).2
    obtain ⟨rp,p2,off,source⟩:=hp q h
    exact ⟨rp,p2,off,source.imp id (fun ⟨r,hr,lt,d⟩=>⟨r,all hp hr,lt,d⟩)⟩
  refine ⟨T,ct,?_,fun q h=>by have:=mem_range.mp (small ct h); omega⟩
  intro q qp q2 off src
  apply all (P:=insert q T) _ (mem_insert_self ..)
  intro y mem
  rcases mem_insert.mp mem with eq|hy
  · subst y
    refine ⟨qp,q2,off,?_⟩
    rcases src with dvd|⟨r,hr,dv⟩
    · exact Or.inl dvd
    · obtain ⟨rr,r2,_,_⟩:=ct r hr
      have qle:=Nat.le_of_dvd (Nat.succ_pos r) dv
      have oq:=Nat.odd_iff.mp (qp.odd_of_ne_two q2)
      have orr:=Nat.odd_iff.mp (rr.odd_of_ne_two r2)
      exact Or.inr ⟨r,mem_insert_of_mem hr,by
        by_contra! le
        have : q=r ∨ q=r+1 := by omega
        rcases this with rfl|h
        · have d1 : q∣1 := by simpa using (Nat.dvd_add_iff_right (dvd_refl q)).mpr dv
          exact qp.not_dvd_one d1
        · omega,dv⟩
  · obtain ⟨pr,n2,oc,dd⟩:=ct y hy
    exact ⟨pr,n2,oc,dd.imp id (fun ⟨r,hr,lt,d⟩=>⟨r,mem_insert_of_mem hr,lt,d⟩)⟩

end OMA.ResidualClosure


/- For all balanced supports at one fixed core, the same forced set leaves a dyadic numerator and an odd divisor of five times the core. -/
namespace OMA.ResidualClosure
open Finset

theorem canonical_saturated {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (∀q, q.Prime → q≠2 → ¬q∣c → (q∣5*U ∨ ∃r∈T,q∣r+1) → q∈T) ∧
    (∀q∈T,q≤5*U) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q)
     let X:=N/N.gcd D; let h:=D/N.gcd D
     h∣5*c ∧ Odd h ∧ h≤X ∧ ∀ V k (S : Finset ℕ), 5∣V →
       (∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) →
       X=2^(X.factorization 2) ∧ 5∣h ∧ h/5∣c ∧
       (∀q∈S\T,q≠5 ∧ ¬q∣(h/5)) ∧
       (V/5)*X*(∏q∈S\T,(q+1))=2^k*(h/5)*(∏q∈S\T,q)) := by
  classical
  have hc:=oc.pos
  obtain ⟨T,ct,closed,small⟩:=saturate (c:=c) (Nat.mul_pos (by decide : 0<5) (hc.trans_le cu))
  refine ⟨T,ct,closed,small,?_⟩
  intro N D X h
  let g:=N.gcd D
  have dp : 0<D := Nat.mul_pos hc (prod_pos (fun q m=>(ct q m).1.pos))
  have gp : 0<g := Nat.gcd_pos_of_pos_right N dp
  have H : h*g=D := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have Z : X*g=N := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have co : h.Coprime X := (Nat.coprime_div_gcd_div_gcd gp).symm
  have divs : (∏q∈T,q)∣5*N := by
    apply Finset.prod_primes_dvd _ (fun q h=>(ct q h).1.prime)
    intro q h
    rcases (ct q h).2.2.2 with dv|⟨r,rt,_,dv⟩
    · exact dv.trans (show 5*U∣5*N by dsimp [N]; rw [←mul_assoc]; exact dvd_mul_right ..)
    · exact (dv.trans (dvd_prod_of_mem (fun r : ℕ=>r+1) rt)).trans
        (show (∏r∈T,(r+1))∣5*N by dsimp [N]; rw [←mul_assoc]; exact dvd_mul_left ..)
  have d5c : h∣5*c := by
    apply co.dvd_of_dvd_mul_left
    have dvd : h*g∣(X*(5*c))*g := by
      rw [H,show X*(5*c)*g=c*(5*(X*g)) by ring,Z]
      exact Nat.mul_dvd_mul_left c divs
    exact Nat.dvd_of_mul_dvd_mul_right gp dvd
  have oh : Odd h := (oc.mul (prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
      (fun q m=>(ct q m).1.odd_of_ne_two (ct q m).2.1))).of_dvd_nat (show h∣D from H ▸ dvd_mul_right ..)
  have dn : D≤N := Nat.mul_le_mul cu (prod_le_prod' (fun q _=>Nat.le_succ q))
  refine ⟨d5c,oh,Nat.div_le_div_right dn,?_⟩
  intro V k S seed ord flat
  have sub:=support hc (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨p,n2,off,src⟩:=ct q qt
    exact ⟨p,n2,off,src.imp (fun d=>d.trans (Nat.mul_dvd_mul_right seed U)) id⟩)
  obtain ⟨hp,hx,ord',eq⟩:=normalize hc cu ord flat sub
  change 0<h at hp
  change h≤X at hx
  change V*X*(∏q∈S\T,(q+1))=2^k*h*(∏q∈S\T,q) at eq
  have ex (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dn : r∣5*N) : r∉S\T := by
    intro rm
    obtain ⟨rs,rt⟩:=mem_sdiff.mp rm
    apply rt (closed r pr r2 (ord r rs).2.2 ?_)
    change r∣5*(U*(∏q∈T,(q+1))) at dn
    rw [←mul_assoc] at dn
    rcases pr.dvd_mul.mp dn with du|ds
    · exact Or.inl du
    · exact Or.inr ((pr.prime.dvd_finsetProd_iff _).mp ds)
  have no (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dn : r∣5*N) :
      ¬r∣2^k*(∏q∈S\T,q) := by
    intro dvd
    rcases pr.dvd_mul.mp dvd with dv|ds
    · exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
    · obtain ⟨q,qm,dv⟩:=(pr.prime.dvd_finsetProd_iff _).mp ds
      exact ex r pr r2 dn ((Nat.prime_dvd_prime_iff_eq pr (ord' q qm).1).mp dv ▸ qm)
  have pow : X=2^(X.factorization 2) := by
    apply Nat.eq_of_factorization_eq (hp.trans_le hx).ne' (by positivity)
    intro r
    by_cases r2 : r=2
    · subst r; rw [Nat.factorization_pow_self Nat.prime_two]
    by_cases pr : r.Prime
    · have nd : ¬r∣X := by
        intro dx
        have dn : r∣5*N := dx.trans ((show X∣N from Z ▸ dvd_mul_right ..).trans (dvd_mul_left ..))
        have dv : r∣h*(2^k*(∏q∈S\T,q)) := by
          rw [show h*(2^k*(∏q∈S\T,q))=2^k*h*(∏q∈S\T,q) by ring,←eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dx V) _
        exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt ((pr.dvd_mul.mp dv).resolve_right (no r pr r2 dn)) dx) co
      rw [Nat.factorization_eq_zero_of_not_dvd nd,Nat.factorization_eq_zero_of_not_dvd (fun d=>r2
        ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)))]
    · simp [Nat.factorization_eq_zero_of_not_prime _ pr]
  have five : 5∣h := by
    have d : 5∣h*(2^k*(∏q∈S\T,q)) := by
      rw [show h*(2^k*(∏q∈S\T,q))=2^k*h*(∏q∈S\T,q) by ring,←eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seed _) _
    exact (Nat.prime_five.dvd_mul.mp d).resolve_right (no _ Nat.prime_five (by decide) (dvd_mul_right ..))
  have hz:=Nat.mul_div_cancel' five
  have vz:=Nat.mul_div_cancel' seed
  refine ⟨pow,five,Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) (hz.symm ▸ d5c),?_,?_⟩
  · intro q qm
    exact ⟨fun e=>ex 5 Nat.prime_five (by decide) (dvd_mul_right ..) (e ▸ qm),
      fun d=>(ord' q qm).2.2 (d.trans (show h/5∣h from ⟨5,(Nat.div_mul_cancel five).symm⟩))⟩
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc _ = (5*(V/5))*X*(∏q∈S\T,(q+1)) := by ring
         _ = 2^k*(5*(h/5))*(∏q∈S\T,q) := by rw [hz,vz,eq]
         _ = _ := by ring

end OMA.ResidualClosure




/- Track both odd and binary allocations between the two coprime Gaussian seed factors. -/
namespace OMA.ResidualGaussian
open Finset

theorem split {F G k d : ℕ} (od : Odd d) {P : Finset ℕ}
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : F*G*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    ∃ T⊆P, ∃ i≤k, ∃ e, e∣d ∧ F*(∏q∈T,(q+1))=2^i*e*(∏q∈T,q) ∧
      G*(∏q∈P\T,(q+1))=2^(k-i)*(d/e)*(∏q∈P\T,q) := by
  classical
  obtain ⟨T,sub,i,e,ed,eq,_,_⟩:=OMA.GeneralComponent.component_divisor od.pos ord bal
  let R:=P\T
  have ep:=Nat.pos_of_dvd_of_pos ed od.pos
  have tp : 0<∏q∈T,q := prod_pos (fun q h=>(ord q (sub h)).1.pos)
  have rem : 2^i*e*(G*(∏q∈R,(q+1)))=2^k*d*(∏q∈R,q) := by
    apply Nat.eq_of_mul_eq_mul_right tp
    rw [←prod_sdiff sub (f:=fun q : ℕ=>q+1),←prod_sdiff sub (f:=fun q : ℕ=>q)] at bal
    calc _ = (2^i*e*(∏q∈T,q))*(G*(∏q∈R,(q+1))) := by ring
         _ = _ := by rw [←eq]; dsimp [R]; linear_combination bal
  have oddR : Odd (∏q∈R,q) := prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
    (fun q h=>(ord q (sdiff_subset h)).1.odd_of_ne_two (ord q (sdiff_subset h)).2.1)
  have oddTotal := od.mul oddR
  have dvd : 2^i∣2^k*(d*(∏q∈R,q)) := by
    rw [←mul_assoc,←rem,mul_assoc]
    exact dvd_mul_right ..
  have cp : (2^i).Coprime (d*(∏q∈R,q)) := (Nat.coprime_two_left.mpr oddTotal).pow_left i
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (cp.dvd_of_dvd_mul_right dvd)
  refine ⟨T,sub,i,le,e,ed,eq,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^i*e from Nat.mul_pos (by positivity) ep)
  calc _ = 2^k*d*(∏q∈R,q) := rem
       _ = (2^i*2^(k-i))*(e*(d/e))*(∏q∈R,q) := by
         rw [←pow_add,show i+(k-i)=k by omega,Nat.mul_div_cancel' ed]
       _ = _ := by dsimp only [R]; ring

end OMA.ResidualGaussian


/- Count prime factors of an odd binary index by allocating Gaussian layers. -/
/- The split is due to futurum-dev and the Gaussian quotient estimate is from the bounded-index reduction. -/









/- Pure Gaussian components cannot occur in a sufficiently large normalized balance. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem margins {m l : ℕ} (idx : m=2*l+1) (big : 30≤l) :
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤10000001*2^m) ∧
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤10000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

theorem window {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 9999999*X≤10000000*C) (upper : 10000000*C≤10000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/1000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 9999999*(X:ℚ)≤10000000*C := by exact_mod_cast lower
  have u : 10000000*(C:ℚ)≤10000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]


/-- The exact output of a pure component lies between its initial seed and
that seed multiplied by the abundance bound of the full ordinary support. -/
theorem output_bounds {C Y M N : ℕ} (_np : 0<N) {P T : Finset ℕ} (sub : T⊆P)
    (pr : ∀q∈P,q.Prime) (bound : (∏q∈P,(1+1/(q:ℚ)))*N≤M)
    (eq : C*(∏q∈T,(q+1))=Y*(∏q∈T,q)) : C≤Y ∧ N*Y≤M*C := by
  have tp : 0<∏q∈T,q := prod_pos (fun q h=>(pr q (sub h)).pos)
  have tpr (q : ℕ) (h : q∈T) := pr q (sub h)
  have lo : ∏q∈T,q≤∏q∈T,(q+1) := prod_le_prod' (fun _ _=>by omega)
  refine ⟨Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C lo).trans_eq eq) tp,?_⟩
  have mono : (∏q∈T,(1+1/(q:ℚ)))≤∏q∈P,(1+1/(q:ℚ))  := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have upper := (mul_le_mul_of_nonneg_right mono (Nat.cast_nonneg N)).trans bound
  rw [OMA.LayerBudget.abundance tpr,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast tp)] at upper
  have ni : (∏q∈T,(q+1))*N≤M*(∏q∈T,q) := by exact_mod_cast upper
  apply Nat.le_of_mul_le_mul_right _ tp
  calc N*Y*(∏q∈T,q) = C*((∏q∈T,(q+1))*N) := by linear_combination N*eq.symm
       _ ≤ _ := by simpa only [mul_comm,mul_assoc,mul_left_comm] using Nat.mul_le_mul_left C ni

theorem left_impossible {m l X d t : ℕ} (idx : m=2*l+1) (large : 30≤l)
    (span : 20*d≤2^l) (gap : 5*d<X) {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
    (lo : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤2^t)
    (hi : X*2^t≤10*d*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) : False := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  change F≤2^t at lo
  change X*2^t≤10*d*F at hi
  have close := (margins idx large).1.1
  change 9999999*2^m≤10000000*F at close
  have top : F≤2^m+2^(l+1)+1 := by
    rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> dsimp only [F] <;> omega
  have et : t=m := by
    apply le_antisymm
    · by_contra! gt
      have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤t by omega)
      rw [pow_succ] at pow
      have low:=Nat.mul_le_mul_left X pow
      have up:=Nat.mul_le_mul_left (10*d) top
      have delta:=Nat.mul_le_mul_right (2^m) (show 10*d+2≤2*X by omega)
      have diff:=Nat.mul_le_mul_right (2^(l+1)) span
      rw [show 2^l*2^(l+1)=2^m by rw [←pow_add]; congr 1; omega] at diff
      have one:=Nat.mul_le_mul_left (10*d) (Nat.one_le_pow (l+1) 2 (by decide))
      have mp:=Nat.two_pow_pos m
      nlinarith only [up,hi,low,delta,diff,one,mp]
    · by_contra! lt
      have h:=Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤ m by omega)
      rw [pow_succ] at h
      have z:=Nat.two_pow_pos t
      omega
  subst t
  exact OMA.GeneralComponent.F_pure_impossible idx (by omega) pr eq

theorem right_impossible {m l t : ℕ} (idx : m=2*l+1) (large : 30≤l)
    {Q : Finset ℕ} (ord : ∀q∈Q,q.Prime ∧ q≠2)
    (eq : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
    (lo : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)≤2^t)
    (hi : 2^t≤2*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)) : False := by
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have five:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at five
  rw [one_mul] at five
  have gw : 5*(G/5)=G := Nat.mul_div_cancel' five
  change G/5≤2^t at lo
  change 2^t≤2*(G/5) at hi
  obtain ⟨low,up⟩:=(margins idx large).2
  change 9999999*2^m≤10000000*G at low
  change 10000000*G≤10000001*2^m at up
  have mtpos:=Nat.two_pow_pos m
  have ttpos:=Nat.two_pow_pos t
  have pm : m=t+2 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+1 by omega)
      rw [pow_succ] at h
      omega
    · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show t+3≤ m by omega)
      rw [pow_add] at h
      omega
  have gs : 0<G := by have := Nat.two_pow_pos m; omega
  have step : (2:ℕ)^m=4*2^t := by rw [pm,pow_add]; ring
  have norm : 4*G*(∏q∈Q,(q+1))=5*2^m*(∏q∈Q,q) := by
    change (G/5)*(∏q∈Q,(q+1))=_ at eq
    rw [←gw,step]; linear_combination 20*eq
  have gap:=window (k:=4) (b:=5) (fun q h=>(ord q h).1) gs (by decide) (by decide) low up norm
  have small : |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 := gap.trans (by norm_num)
  exact pure_quarter ord eq small

end OMA.ResidualGaussian


/- Quantize the Gaussian component's binary output using its fixed odd divisor. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem allocation_index {m l H i e d X : ℕ} (idx : m=2*l+1) (_big : 30≤l)
    (dp : 0<d) (ed : e∣d) (span : 32*d^2≤2^l) (gap : 5*d<X)
    (low : 2^m+1≤H+2^(l+1)) (high : H≤2^m+2^(l+1)+1)
    (lo : H≤2^i*e) (hi : X*(2^i*e)≤10*d*H) :
    m=i+Nat.log 2 e ∧ X*e≤10*d*2^(Nat.log 2 e) := by
  have ep:=Nat.pos_of_dvd_of_pos ed dp
  have ec:=Nat.le_of_dvd dp ed
  let k:=Nat.log 2 e
  have ph : 2^k≤e := Nat.pow_log_le_self _ ep.ne'
  have up : e<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have size : 2^(k+1)≤2^l := by
    rw [pow_succ]; nlinarith only [span,ph,ec,dp,Nat.le_mul_self d]
  have kl : k+1≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
  have lower := OMA.GeneralComponent.no_lower idx kl low lo up
  have eq : m=i+k := by
    apply le_antisymm (by omega)
    by_contra! gt
    have rise:=Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤ i+k by omega)
    rw [pow_succ,pow_add] at rise
    have shifted:=Nat.mul_le_mul_left (2^i) ph
    have bot:=Nat.mul_le_mul_left X (rise.trans shifted)
    have top:=Nat.mul_le_mul_left (10*d) high
    have delta:=Nat.mul_le_mul_right (2^m) (show 10*d+2≤2*X by omega)
    have coarse : 20*d≤2^l := by nlinarith only [span,Nat.le_mul_self d]
    have diff:=Nat.mul_le_mul_right (2^(l+1)) coarse
    rw [show (2:ℕ)^l*2^(l+1)=2^m by rw [←pow_add]; congr 1; omega] at diff
    have unit:=Nat.mul_le_mul_left (10*d) (Nat.one_le_pow (l+1) 2 (by decide))
    have mp:=Nat.two_pow_pos m
    nlinarith only [top,hi,bot,delta,diff,unit,mp]
  refine ⟨eq,?_⟩
  have split : (2:ℕ)^l*2^(l+1)=2^m := by rw [←pow_add]; congr 1; omega
  have pows : (2:ℕ)^i*2^k=2^m := by rw [←pow_add,←eq]
  have width : 10*d*(2^(l+1)+1)<2^i := by
    by_contra! neg
    have scale := Nat.mul_le_mul_right (2^k) neg
    have expc := Nat.mul_le_mul_left (10*d*(2^(l+1)+1)) (ph.trans ec)
    have strong := Nat.mul_le_mul_right (2^(l+1)) span
    rw [split] at strong
    have ge:=Nat.mul_le_mul_left (d^2) (Nat.one_le_pow (l+1) 2 (by decide))
    have pos := Nat.mul_pos (Nat.pow_pos dp (n:=2)) (Nat.two_pow_pos (l+1))
    nlinarith only [scale,expc,strong,pows,ge,pos]
  change X*e≤10*d*2^k
  by_contra! small
  have discr:=Nat.mul_le_mul_left (2^i) (show 10*d*2^k+1≤X*e by omega)
  have top:=Nat.mul_le_mul_left (10*d) high
  rw [←pows] at top
  nlinarith only [discr,hi,top,width]

end OMA.ResidualGaussian


/- Unless the binary exponent is already bounded, the normalized fixed charge splits into two proper factors. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem abundance_bound {b X d : ℕ} (dp : 0<d) {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (flat : (b+1)*X*(∏q∈Q,(q+1))=b*(10*d)*(∏q∈Q,q)) :
    (∏q∈Q,(1+1/(q:ℚ)))*X<10*d ∧ X<10*d := by
  have pz : (0:ℚ)<(∏q∈Q,q : ℕ) := by exact_mod_cast prod_pos (fun q h=>(pr q h).pos)
  have h : ((b:ℚ)+1)*X*(∏q∈Q,(q+1):ℕ)=b*(10*d)*(∏q∈Q,q:ℕ) := by exact_mod_cast flat
  have lower : 1≤(∏q∈Q,(1+1/(q:ℚ))) := one_le_prod (fun q _=>le_add_of_nonneg_right (by positivity))
  have a : (∏q∈Q,(1+1/(q:ℚ)))*X<10*d := by
    rw [OMA.LayerBudget.abundance pr,div_mul_eq_mul_div,div_lt_iff₀ pz]
    have dp' : (0:ℚ)<d := by exact_mod_cast dp
    by_contra! neg
    have mul:=mul_le_mul_of_nonneg_left neg (show (0:ℚ)≤b+1 by positivity)
    nlinarith only [h,mul,mul_pos dp' pz]
  refine ⟨a,?_⟩
  have := (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg X)).trans_lt a
  exact_mod_cast (show (X:ℚ)<10*d by simpa using this)

theorem proper {m l s d : ℕ} (idx : m=2*l+1) (lg : 30≤l) (od : Odd d) (span : 32*d^2≤2^l)
    (sk : s≤2*m+1) (gap : 5*d<2^s) {P : Finset ℕ} (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : ((4^m+1)/5)*2^s*(∏q∈P,(q+1))=2^(2*m+1)*d*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ e i : ℕ, e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^i*e*(∏q∈T,q) ∧
      ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P\T,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈P\T,q) := by
  classical
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have gs:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have fact : F*(G/5)=(4^m+1)/5 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    rw [show 5*(F*(G/5))=F*(5*(G/5)) by ring,Nat.mul_div_cancel' gs,Nat.mul_div_cancel' five]
    exact factor_pair om
  have pm : (2:ℕ)^(2*m+1)=2*4^m := by rw [pow_succ,pow_mul]; ring
  have bal : F*(G/5)*(∏q∈P,(q+1))=2^(2*m+1-s)*d*(∏q∈P,q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^s by positivity)
    calc _ = ((4^m+1)/5)*2^s*(∏q∈P,(q+1)) := by rw [fact]; ring
         _ = 2^(2*m+1)*d*(∏q∈P,q) := flat
         _ = (2^s*2^(2*m+1-s))*d*(∏q∈P,q) := by rw [←pow_add,show s+(2*m+1-s)=2*m+1 by omega]
         _ = _ := by ring
  have num : (4^m+1)*2^s*(∏q∈P,(q+1))=4^m*(10*d)*(∏q∈P,q) := by
    calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈P,(q+1))) := by
              conv_lhs => rw [←Nat.mul_div_cancel' five]
              ring
         _ = _ := by rw [flat,pm]; ring
  have pr q (h : q∈P) := (ord q h).1
  obtain ⟨cap,_⟩:=abundance_bound od.pos pr num
  obtain ⟨T,sub,i,_,e,ed,eq,comp⟩:=split od ord bal
  have heft := output_bounds (N:=2^s) (M:=10*d) (by positivity) sub pr (by exact_mod_cast cap.le) eq
  have low : 2^m+1≤F+2^(l+1) := by rcases opposite_deviations idx with ⟨f,_⟩|⟨_,f⟩ <;> dsimp only [F] <;> omega
  have high : F≤2^m+2^(l+1)+1 := by rcases opposite_deviations idx with ⟨f,_⟩|⟨_,f⟩ <;> dsimp only [F] <;> omega
  obtain ⟨index,disc⟩:=allocation_index idx lg od.pos ed span gap low high heft.1 heft.2
  have ep:=Nat.pos_of_dvd_of_pos ed od.pos
  have et : e≠1 := by
    rintro rfl
    rw [show Nat.log 2 1=0 by decide,Nat.add_zero] at index
    rw [←index,mul_one] at eq
    exact OMA.GeneralComponent.F_pure_impossible idx (by omega) (fun q h=>pr q (sub h)) eq
  have lt : e<d := by
    apply lt_of_le_of_ne (Nat.le_of_dvd od.pos ed)
    intro same
    subst e
    rw [Nat.div_self ep,mul_one] at comp
    have ub : (∏q∈P,(1+1/(q:ℚ)))*1≤(2:ℕ) := by
      have g : (10*d:ℕ)<2*2^s := by omega
      have gg : (10:ℚ)*d<2*((2^s:ℕ):ℚ) := by exact_mod_cast g
      have z : (0:ℚ)<((2^s:ℕ):ℚ) := by positivity
      rw [mul_one]
      exact (lt_of_mul_lt_mul_right (cap.trans gg) z.le).le
    obtain ⟨lo,hi⟩:=output_bounds (M:=2) (N:=1) (by decide) (T:=P\T) sdiff_subset pr (by simpa using ub) comp
    exact right_impossible idx lg (fun q h=>⟨pr q (sdiff_subset h),(ord q (sdiff_subset h)).2.1⟩) comp lo (by simpa using hi)
  exact ⟨T,sub,e,i,ed,by omega,lt,index,disc,eq,comp⟩

end OMA.ResidualGaussian


/- Pick the normalized charge and the binary cutoff before any support or index. -/







/- Stream checked prefix rows in preorder. Each row contains its cutoff
and its surviving children; the pending stack reconstructs the prefix. -/
namespace OMA.MultiPrimePrefix
open Finset

private theorem gcd_grow {P Q : Finset ℕ} (sub : P⊆Q) :
    (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

private theorem gcd_factor_divisors {ds : List ℕ} (pr : ∀p∈ds,p.Prime) {v : ℕ} (dv : v∣ds.prod) :
    v∈ds.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1} := by
  induction ds generalizing v with
  | nil => simpa using Nat.eq_one_of_dvd_one dv
  | cons p ps ih =>
    obtain ⟨a,b,ap,bp,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show v∣p*ps.prod from dv)
    have bm := ih (fun r h=>pr r (List.mem_cons_of_mem _ h)) bp
    rcases (pr p (List.mem_cons_self ..)).eq_one_or_self_of_dvd a ap with rfl|rfl
    · simpa only [one_mul,List.foldr_cons] using mem_union_left _ bm
    · exact mem_union_right _ (mem_image.mpr ⟨_,bm,rfl⟩)

/-- A valid stream consumes every possible prefix. Finite composite
witnesses provide small kernel computations for large rejected candidates. -/
theorem gcd_blocks {d C t start : ℕ} {Q P₀ F Wits : Finset ℕ} {lo hi : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (upper : (∏q∈Q,(1+1/(q:ℚ)))≤hi)
    (initial : Q.filter (fun r=>r ≤ start)=P₀) (chunks : List (List (ℕ×List ℕ))) :
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        let reject := decide (∃v∈Wits,1<q.gcd v ∧ q.gcd v<q)
        decide (b<q → q≤B → q∉F → ¬q∣d → q∉row.2 → reject=false →
          hi<ab P*(1+1/(q:ℚ)))
      let exps (I : Finset ℕ) (δ : ℕ) : Bool :=
        let base := δ*(∏r∈I,r)
        let lo := Nat.log 2 ((b+1)/base)
        let high := Nat.log 2 ((B+1)/base)
        if B+1<base then true else (List.range (high+1-lo)).all (fun k=>test I δ (lo+k))
      let ds := rem.primeFactorsList.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1}
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈ds,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    let raw (s : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) :=
      match s with
      | []=>[]
      | (_,P)::rest=>row.2.map (fun q=>(q,insert q P)) ++ rest
    let jump (s : List (ℕ×Finset ℕ)) (chunk : List (ℕ×List ℕ)) := chunk.foldl raw s
    let init := [(start,P₀)]
    chunks.foldl jump init=[] →
    (∀i : ℕ, i<chunks.length →
      (chunks[i]!).foldlM step ((chunks.take i).foldl jump init)=some ((chunks.take (i+1)).foldl jump init)) →
    False := by
  intro ab check step raw jump init ending tests
  let possible (z : ℕ×Finset ℕ) := Q.filter (fun r=>r≤z.1)=z.2
  have reach (rows : List (ℕ×List ℕ)) (finish : List (ℕ×Finset ℕ)) (todo : List (ℕ×Finset ℕ)) (todoProof : ∃z∈todo,possible z)
      (cert : rows.foldlM step todo=some finish) : ∃z∈finish,possible z := by
    induction rows generalizing todo with
    | nil =>
      change some todo=some finish at cert
      have eq := Option.some.inj cert
      exact eq ▸ todoProof
    | cons row rows ih =>
      cases todo with
      | nil => simp at todoProof
      | cons hd rest =>
        obtain ⟨b,P⟩ := hd
        by_cases high : hi<ab P
        · simp only [List.foldlM_cons,step,if_pos high] at cert
          apply ih rest ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            have sub : P⊆Q := hp ▸ filter_subset ..
            exact (not_lt_of_ge ((gcd_grow sub).trans upper) high).elim
          · exact ⟨z,hr,hp⟩
        by_cases good : check b P row=true
        · simp only [List.foldlM_cons,step,if_neg high,if_pos good] at cert
          apply ih (row.2.map (fun q=>(q,insert q P)) ++ rest) ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            let B := row.1
            let n := 2*((Nat.log 2 B-1)/2)+1
            let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
            let rem := d/d.gcd (∏r∈P,(r+1))
            simp only [check,Bool.and_eq_true,decide_eq_true_eq] at good
            obtain ⟨⟨rise,n3,cut,small⟩,ck⟩ := good
            let F' := F∪(Icc (b+1) B).filter (fun q=>q∣d ∨ hi<ab P*(1+1/(q:ℚ)))
            have ps : P⊆Q := hp ▸ filter_subset ..
            have off' (q : ℕ) (hq : q∈Q) : q∉F' := by
              intro hz
              rcases mem_union.mp hz with hf|hs
              · exact off _ hq hf
              obtain ⟨interval,hd|gt⟩:=mem_filter.mp hs
              · exact (ord q hq).2.2 hd
              · have fresh : q∉P := by
                  intro hm
                  have a := (mem_Icc.mp interval).1
                  have k := (mem_filter.mp (hp.symm ▸ hm : q∈Q.filter (fun r=>r≤b))).2
                  omega
                have u := (gcd_grow (insert_subset hq ps)).trans upper
                rw [prod_insert fresh,mul_comm] at u
                exact (not_lt_of_ge u) gt
            obtain ⟨q,mem,pref⟩ := branch (A:=A) (F:=F') (R:=row.2.toFinset) (n:=n) (rem:=rem)
              dp ord flat off' lower hp rfl rfl rise ⟨_,rfl⟩ n3 cut le_rfl small (by
                intro I hiI δ hδ j hj q bq qB no nmem
                have outside : q∉F := fun h=>no (mem_union_left _ h)
                have rest : ¬(q∣d ∨ hi<ab P*(1+1/(q:ℚ))) := fun h=>
                  no (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,qB⟩,h⟩))
                have dvd := Nat.mem_divisors.mp hδ
                have dd := gcd_factor_divisors (ds:=rem.primeFactorsList) (fun p hm=>Nat.prime_of_mem_primeFactorsList hm)
                  (v:=δ) (by rw [Nat.prod_primeFactorsList dvd.2]; exact dvd.1)
                have basele : δ*(∏r∈I,r)≤B+1 := by
                  have m := Nat.mul_le_mul_right (δ*(∏r∈I,r)) (Nat.one_le_two_pow (n:=j))
                  dsimp only [q] at qB
                  rw [mul_assoc] at qB
                  omega
                let base := δ*(∏r∈I,r)
                have pos : 0<base := by
                  by_contra! nz
                  have z : base=0 := by omega
                  change b<2^j*δ*(∏r∈I,r)-1 at bq
                  rw [mul_assoc,show δ*(∏r∈I,r)=0 from z,mul_zero] at bq
                  omega
                have top : 2^j*base≤row.1+1 := by
                  change 2^j*δ*(∏r∈I,r)-1≤row.1 at qB
                  rw [mul_assoc] at qB
                  change 2^j*(δ*(∏r∈I,r))≤row.1+1; omega
                have bot : b+1≤2^j*base := by
                  change b<2^j*δ*(∏r∈I,r)-1 at bq
                  rw [mul_assoc] at bq
                  change b+1≤2^j*(δ*(∏r∈I,r)); omega
                have st : Nat.log 2 ((b+1)/base)≤j := by
                  rw [←Nat.log_pow (b:=2) (by decide) j]
                  apply Nat.log_mono_right
                  exact (Nat.div_le_iff_le_mul pos).mpr (by omega)
                have en : j≤Nat.log 2 ((row.1+1)/base) := Nat.le_log_of_pow_le (by decide)
                  ((Nat.le_div_iff_mul_le pos).mpr top)
                have tested := ck I hiI δ dd
                change δ*(∏r∈I,r)≤row.1+1 at basele
                rw [if_neg (not_lt_of_ge basele)] at tested
                simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,decide_eq_false_iff_not] at tested
                by_cases witness : ∃v∈Wits,1<q.gcd v ∧ q.gcd v<q
                · obtain ⟨v,_,v1,vq⟩:=witness
                  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left q v) v1 vq
                · let lo := Nat.log 2 ((b+1)/base)
                  have add : Nat.log 2 ((b+1)/(δ*(∏r∈I,r)))+(j-lo)=j := by change lo+(j-lo)=j; omega
                  have ran : j-lo<Nat.log 2 ((row.1+1)/(δ*(∏r∈I,r)))+1-Nat.log 2 ((b+1)/(δ*(∏r∈I,r))) := by
                    change j-lo<Nat.log 2 ((row.1+1)/base)+1-lo; dsimp only [lo]; omega
                  have t := tested (j-lo) ran
                  rw [add] at t
                  exact (rest (Or.inr (t bq qB outside (fun h=>rest (Or.inl h)) (fun h=>nmem (List.mem_toFinset.mpr h)) witness))).elim)
            exact ⟨(q,insert q P),List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_toFinset.mp mem,rfl⟩),pref⟩
          · exact ⟨z,List.mem_append_right _ hr,hp⟩
        · simp [List.foldlM_cons,step,high,good] at cert
  have finish (bs : List (List (ℕ×List ℕ))) (st : List (ℕ×Finset ℕ)) (has : ∃z∈st,possible z)
      (last : bs.foldl jump st=[]) (ok : ∀i : ℕ, i<bs.length →
        (bs[i]!).foldlM step ((bs.take i).foldl jump st)=some ((bs.take (i+1)).foldl jump st)) : False := by
    induction bs generalizing st with
    | nil => change st=[] at last; subst st; simp at has
    | cons chunk bs ih =>
      have first := ok 0 (by simp)
      change chunk.foldlM step st=some (jump st chunk) at first
      apply ih (jump st chunk) (reach chunk _ st has first) last
      intro i hi
      have next := ok (i+1) (by simp [hi])
      simpa only [List.getElem!_cons_succ,List.take_succ_cons,List.foldl_cons] using next
  exact finish chunks init ⟨_,List.mem_singleton_self _,initial⟩ ending tests
end OMA.MultiPrimePrefix

/- Remove the ancestors of all odd core primes. The unaffected forest is
pure and the cost of removing the ancestors is bounded separately at each
core prime, with its exact multiplicity in the flat equation. The path
potential is from futurum-dev's forest bound (PR 65946). -/
namespace OMA.CoreTailSplit
open Finset OMA.LayerBudget

private theorem used_bound {C c t r : ℕ} {P : Finset ℕ} (hc : 0<c)
    (pr : ∀q∈P,q.Prime ∧ ¬q∣c) (rp : r.Prime) (r2 : r≠2) (rc : r∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    (∑q∈P,(q+1).factorization r)≤c.factorization r := by
  have qp : (∏q∈P,q)≠0 := prod_ne_zero_iff.mpr (fun q h=>(pr q h).1.ne_zero)
  have qsp : (∏q∈P,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _=>by omega)
  have cp : C≠0 := by
    intro he; rw [he,zero_mul] at flat
    exact (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hc.ne') qp) flat.symm
  have right : ¬r∣(∏q∈P,q) := by
    intro d
    obtain ⟨q,qs,dv⟩ := (rp.prime.dvd_finsetProd_iff _).mp d
    exact (pr q qs).2 (((Nat.prime_dvd_prime_iff_eq rp (pr q qs).1).mp dv) ▸ rc)
  have n2 : ¬r∣2^t := fun d=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  have v := congrArg (fun n : ℕ=>n.factorization r) flat
  simp only [Nat.factorization_mul cp qsp,Nat.factorization_mul (by positivity : 2^t*c≠0) qp,
    Nat.factorization_mul (by positivity : 2^t≠0) hc.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd right,Nat.factorization_eq_zero_of_not_dvd n2,zero_add,add_zero,
    Nat.factorization_prod (fun q (_ : q∈P)=>show q+1≠0 by omega),Finsupp.finsetSum_apply] at v
  omega

private theorem terminal_bound {c : ℕ} {P L : Finset ℕ} {g : ℕ→ℕ}
    (sub : L⊆P) (pr : ∀q∈P,q.Prime ∧ q≠2)
    (endpt : ∀q∈L,g q∈c.primeFactors ∧ g q≠2 ∧ g q∣q+1)
    (budget : ∀r∈c.primeFactors,r≠2 → (∑q∈P,(q+1).factorization r)≤c.factorization r) :
    (∏q∈L,(((q:ℚ)+1)/(q-1:ℚ)))≤∏r∈c.primeFactors,((r:ℚ)/(r-1:ℚ))^(c.factorization r) := by
  classical
  let R (r : ℕ) : ℚ := (r:ℚ)/(r-1:ℚ)
  have r1 (r : ℕ) (hr : r∈c.primeFactors) : 1≤R r := by
    have gt : (1:ℚ)<r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).one_lt
    exact (le_div_iff₀ (by linarith : (0:ℚ)<r-1)).mpr (by linarith)
  have each (q : ℕ) (hq : q∈L) : ((q:ℚ)+1)/(q-1:ℚ)≤R (g q) := by
    obtain ⟨core,n2,dv⟩ := endpt q hq
    have prime := Nat.prime_of_mem_primeFactors core
    have ge : (2:ℚ)*(g q)≤q+1 := by exact_mod_cast two_mul_le prime n2 (pr q (sub hq)).1 (pr q (sub hq)).2 dv
    have p1 : (1:ℚ)<g q := by exact_mod_cast prime.one_lt
    have q1 : (1:ℚ)<q := by exact_mod_cast (pr q (sub hq)).1.one_lt
    dsimp [R]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have count (r : ℕ) (hr : r∈c.primeFactors) : (L.filter (g · = r)).card≤c.factorization r := by
    let D := L.filter (g · = r)
    by_cases n2 : r=2
    · have empty : D=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro q h; obtain ⟨hL,eq⟩ := mem_filter.mp h; exact (endpt q hL).2.1 (eq.trans n2))
      change D.card≤_; simp [empty]
    calc
      D.card = ∑_q∈D,1 := by simp
      _ ≤ ∑q∈D,(q+1).factorization r := sum_le_sum (fun q h=>by
        obtain ⟨ql,eq⟩ := mem_filter.mp h
        exact (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd (by omega) (eq ▸ (endpt q ql).2.2))
      _ ≤ ∑q∈P,(q+1).factorization r := sum_le_sum_of_subset_of_nonneg
        (show D⊆P from (filter_subset ..).trans sub) (by intros; omega)
      _ ≤ _ := budget r hr n2
  calc
    _ ≤ ∏q∈L,R (g q) := prod_le_prod (fun q h=>by
      have q1 : (1:ℚ)<q := by exact_mod_cast (pr q (sub h)).1.one_lt
      exact div_nonneg (by positivity) (by linarith)) each
    _ = ∏r∈c.primeFactors,∏_q∈L.filter (g · = r),R r :=
      (prod_fiberwise_of_maps_to' (fun q h=>(endpt q h).1) R).symm
    _ ≤ _ := prod_le_prod (fun r hr=>prod_nonneg (by intros; exact zero_le_one.trans (r1 r hr)))
      (fun r hr=>by rw [prod_const]; exact pow_le_pow_right₀ (r1 r hr) (count r hr))

/-- Deleting exactly the ordinary primes reached above a core prime leaves
a closed forest with simple, uniquely supplied odd children. -/
theorem split {C c t : ℕ} {P : Finset ℕ} (hc : 0<c)
    (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    ∃Q⊆P, (∀p∈Q,∀r,r.Prime → r≠2 → r∣p+1 → r∈Q) ∧
      (∀r∈Q,∀p∈Q,∀s∈Q,r∣p+1 → r∣s+1 → p=s) ∧
      (∀p∈Q,∀r,r.Prime → r≠2 → ¬r*r∣p+1) ∧
      (∏q∈P,(1+1/(q:ℚ))) ≤ (∏q∈Q,(1+1/(q:ℚ)))*
        ∏r∈c.primeFactors,((r:ℚ)/(r-1:ℚ))^(c.factorization r) := by
  classical
  have pair q (h : q∈P) := And.intro (pr q h).1 (pr q h).2.1
  have eq : C*1*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q) := by simpa using flat
  have ker (r : ℕ) (rr : r.Prime) (dv : r∣c) : r∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨rr,dv,hc.ne'⟩
  obtain ⟨cl,_,un,_,_,sq,_,_⟩ := Generic.facts pair ker eq
  let E (r p : ℕ) := r.Prime ∧ r≠2 ∧ r∣p+1 ∧ p∈P
  let Bad (p : ℕ) := ∃r∈c.primeFactors,r≠2 ∧ Relation.ReflTransGen E r p
  let Q := P.filter (fun q=>¬Bad q)
  let X := P\Q
  have sub : Q⊆P := filter_subset ..
  have xs : X⊆P := sdiff_subset
  have off (p : ℕ) (h : p∈P) : p∉c.primeFactors := fun hm=>(pr p h).2.2 (Nat.dvd_of_mem_primeFactors hm)
  have closed (p : ℕ) (hp : p∈Q) (r : ℕ) (rp : r.Prime) (r2 : r≠2) (d : r∣p+1) : r∈Q := by
    have edge : E r p := ⟨rp,r2,d,sub hp⟩
    have good : ¬Bad r := fun ⟨u,um,u2,pat⟩=>(mem_filter.mp hp).2 ⟨u,um,u2,pat.tail edge⟩
    have outside : r∉c.primeFactors := fun rm=>good ⟨r,rm,r2,Relation.ReflTransGen.refl⟩
    exact mem_filter.mpr ⟨cl r rp r2 outside p (sub hp) d,good⟩
  refine ⟨Q,sub,closed,(fun r hr p hp s hs=>un r (pr r (sub hr)).1 (pr r (sub hr)).2.1
    (off r (sub hr)) p (sub hp) s (sub hs)),?_,?_⟩
  · intro p hp r rp r2 dv
    have rm := closed p hp r rp r2 ((dvd_mul_right r r).trans dv)
    exact sq r rp r2 (off r (sub rm)) p (sub hp) dv
  have child (q : ℕ) (hq : q∈X) : ∃u,u.Prime ∧ u≠2 ∧ u∣q+1 ∧ (u∈c.primeFactors ∨ u∈X) := by
    have bad : Bad q := by by_contra no; exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨xs hq,no⟩)
    obtain ⟨r,rc,n2,path⟩ := bad
    rcases path.cases_tail with eq|⟨u,ru,edge⟩
    · exact (off q (xs hq) (eq.symm ▸ rc)).elim
    refine ⟨u,edge.1,edge.2.1,edge.2.2.1,?_⟩
    by_cases uc : u∈c.primeFactors
    · exact Or.inl uc
    refine Or.inr (mem_sdiff.mpr ⟨cl u edge.1 edge.2.1 uc q (xs hq) edge.2.2.1,?_⟩)
    exact fun h=>(mem_filter.mp h).2 ⟨r,rc,n2,ru⟩
  let g (q : ℕ) := if h : q∈X then (child q h).choose else 1
  have dg (q : ℕ) (h : q∈X) : (g q).Prime ∧ g q≠2 ∧ g q∣q+1 ∧ (g q∈c.primeFactors ∨ g q∈X) := by
    simpa only [g,dif_pos h] using (child q h).choose_spec
  let L := X.filter (fun q=>g q∉X)
  let β (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
  have lx : L⊆X := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,β q := path_bound g β X.card X rfl
    (fun q h=>(pr q (xs h)).1.pos)
    (fun q h hch=>by
      have two := two_mul_le (dg q h).1 (dg q h).2.1 (pr q (xs h)).1 (pr q (xs h)).2.1 (dg q h).2.2.1
      have := (dg q h).1.two_le; omega)
    (fun q h s hs hch eq=>un _ (dg q h).1 (dg q h).2.1 (off _ (xs hch))
      q (xs h) s (xs hs) (dg q h).2.2.1 (eq ▸ (dg s hs).2.2.1))
    (fun q h=>one_add_le_B (pr q (xs h)).1.two_le)
    (fun q h _=>B_step (dg q h).1.two_le
      (two_mul_le (dg q h).1 (dg q h).2.1 (pr q (xs h)).1 (pr q (xs h)).2.1 (dg q h).2.2.1))
  have bound := terminal_bound (g:=g) (c:=c) (lx.trans xs) pair (fun q h=>by
    have spec := dg q (lx h)
    exact ⟨spec.2.2.2.resolve_right (mem_filter.mp h).2,spec.2.1,spec.2.2.1⟩)
    (fun r h n2=>used_bound hc (fun q h=>⟨(pr q h).1,(pr q h).2.2⟩)
      (Nat.prime_of_mem_primeFactors h) n2 (Nat.dvd_of_mem_primeFactors h) flat)
  rw [←prod_sdiff sub (f:=fun q : ℕ=>1+1/(q:ℚ)),mul_comm (∏_∈P\Q,_)]
  exact mul_le_mul_of_nonneg_left (path.trans bound) (prod_nonneg (fun _ _=>by positivity))

end OMA.CoreTailSplit

/- Removing all paths to a single exceptional prime leaves an exact pure balance. -/
namespace OMA.ResidualGaussian
open Finset

theorem closed_pure {p C t : ℕ} {P Q : Finset ℕ} (pp : p.Prime) (p2 : p≠2)
    (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣p) (sub : Q⊆P)
    (closed : ∀q∈Q,∀r,r.Prime → r≠2 → r∣q+1 → r∈Q)
    (flat : C*(∏q∈P,(q+1))=2^t*p*(∏q∈P,q)) :
    ∃K, K*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q) := by
  let W:=∏q∈Q,(q+1)
  have avoid {r : ℕ} (rp : r.Prime) (r2 : r≠2) (outside : r∉Q) : ¬r∣W := by
    intro dvd
    obtain ⟨q,m,h⟩:=(rp.prime.dvd_finsetProd_iff _).mp dvd
    exact outside (closed q m r rp r2 h)
  have np : p∉Q := fun h=>(ordinary p (sub h)).2.2 dvd_rfl
  have cop : W.Coprime (p*(∏q∈P\Q,q)) := by
    apply Nat.Coprime.mul_right ((pp.coprime_iff_not_dvd.mpr (avoid pp p2 np)).symm)
    refine Nat.Coprime.prod_right (fun r h=>?_)
    obtain ⟨mem,no⟩:=mem_sdiff.mp h
    obtain ⟨rp,r2,_⟩:=ordinary r mem
    exact (rp.coprime_iff_not_dvd.mpr (avoid rp r2 no)).symm
  have dvd : W∣(2^t*(∏q∈Q,q))*(p*(∏q∈P\Q,q)) := by
    have eq:(2^t*(∏q∈Q,q))*(p*(∏q∈P\Q,q))=2^t*p*(∏q∈P,q) := by
      rw [←prod_sdiff sub (f:=fun q : ℕ=>q)]
      ring
    rw [eq,←flat]
    exact dvd_mul_of_dvd_right (prod_dvd_prod_of_subset Q P (fun q:ℕ=>q+1) sub) _
  obtain ⟨K,hK⟩:=cop.dvd_of_dvd_mul_right dvd
  exact ⟨K,by simpa only [W,mul_comm] using hK.symm⟩

theorem prime_tail {p C t : ℕ} {P : Finset ℕ} (pp : p.Prime) (p2 : p≠2)
    (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣p)
    (flat : C*(∏q∈P,(q+1))=2^t*p*(∏q∈P,q)) :
    ∃Q⊆P, (∃K,K*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) ∧
      (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ)))*((p:ℚ)/(p-1:ℚ)) := by
  obtain ⟨Q,sub,cl,_,_,lim⟩:=OMA.CoreTailSplit.split pp.pos ordinary flat
  refine ⟨Q,sub,closed_pure pp p2 ordinary sub cl flat,?_⟩
  simpa [pp.primeFactors,pp.factorization_self] using lim

end OMA.ResidualGaussian

/- Pick the normalized charge and the binary cutoff before any support or index. -/
namespace OMA.ResidualGaussian
open Finset

theorem fixed_split_only {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let s:=(N/N.gcd D).factorization 2
     let d:=(D/N.gcd D)/5
     ∀ m l (P : Finset ℕ), m=2*l+1 → (30≤l ∧ 32*d^2≤2^l) →
       (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) →
       Odd d ∧ d∣c ∧ 5*d<2^s ∧ 2^s<10*d ∧
       ∃ L R : Finset ℕ, ∃ e i : ℕ, L∪R=P\T ∧ Disjoint L R ∧ (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) ∧
         e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
         (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) ∧
         ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) := by
  classical
  obtain ⟨T,cert,_,_,data⟩:=OMA.ResidualClosure.canonical_saturated oc cu
  refine ⟨T,cert,?_⟩
  intro N D s d m l P idx lg ord flat
  let X:=N/N.gcd D
  let h:=D/N.gcd D
  obtain ⟨_,oh,le,all⟩:=data
  change h≤X at le
  have om : Odd m:=⟨l,idx⟩
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  obtain ⟨dy,hd,dc,avoid,eq⟩:=all (4^m+1) (2*m+1) P five ord flat
  change X=2^s at dy
  change 5∣h at hd
  change d∣c at dc
  have dz : 5*d=h := Nat.mul_div_cancel' hd
  have od : Odd d := oh.of_dvd_nat (show d∣h from ⟨5,(Nat.div_mul_cancel hd).symm⟩)
  have gx : 5*d<2^s := by
    have not5 : ¬5∣(2:ℕ)^s := fun dv=>(by decide : ¬5∣2) (Nat.prime_five.dvd_of_dvd_pow dv)
    apply lt_of_le_of_ne (dz ▸ dy ▸ le)
    intro same
    exact not5 (same ▸ dvd_mul_right ..)
  let Q:=P\T
  have qs (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 ∧ ¬q∣d :=
    ⟨(ord q (sdiff_subset hq)).1,(ord q (sdiff_subset hq)).2.1,(avoid q hq).2⟩
  change ((4^m+1)/5)*X*(∏q∈Q,(q+1))=2^(2*m+1)*d*(∏q∈Q,q) at eq
  rw [dy] at eq
  have ux : 2^s<10*d := by
    have b : (4^m+1)*2^s*(∏q∈Q,(q+1))=4^m*(10*d)*(∏q∈Q,q) := by
      calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈Q,(q+1))) := by
                conv_lhs => rw [←Nat.mul_div_cancel' five]
                ring
           _ = _ := by rw [eq,pow_succ,pow_mul]; ring
    exact (abundance_bound od.pos (fun q h=>(qs q h).1) b).2
  have cap : 10*d ≤ 32*d^2 := by have := od.pos; nlinarith only [Nat.mul_self_le_mul_self (show 1≤d by omega),Nat.le_mul_self d]
  have sl : s≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ux.le.trans (cap.trans lg.2))
  obtain ⟨L,sub,iE,i,ed,one,proper,ix,lt,left,right⟩:=OMA.ResidualGaussian.proper idx lg.1 od
    lg.2 (by omega : s≤2*m+1) gx qs eq
  refine ⟨od,dc,gx,ux,L,Q\L,iE,i,union_sdiff_of_subset sub,(Finset.disjoint_left.mpr (fun q hl hr=>(mem_sdiff.mp hr).2 hl)),?_,ed,one,proper,ix,lt,left,right⟩
  intro q mem
  have mq : q∈Q := (mem_union.mp mem).elim (fun h=>sub h) (fun hh=>sdiff_subset hh)
  exact ⟨(qs q mq).1,(qs q mq).2.1,(avoid q mq).1,(qs q mq).2.2⟩
end OMA.ResidualGaussian

/- There are only two possible abundance ratios if the two Gaussian charges are equal. -/
namespace OMA.ResidualGaussian

theorem square_scale {p s : ℕ} (pos : 0<p) (gap : 5*p^2 < 2^s)
    (disc : 2^s*p ≤ 10*p^2*2^(Nat.log 2 p)) :
    let k:=Nat.log 2 p
    let u:ℕ:=2^k
    (s=k+k+3 ∨ s=k+k+4) ∧
    ∃ t : ℚ, (t=5/4 ∨ t=5/8) ∧
      ((5*2^(k+1)*p:ℕ):ℚ)/((2^s:ℕ):ℚ)=t*((p:ℚ)/(u:ℚ)) := by
  intro k u
  have lo : u≤p := Nat.pow_log_le_self _ pos.ne'
  have hi : p<2*u := by
    have h:=Nat.lt_pow_succ_log_self (by decide : 1<2) p
    simpa only [k,u,pow_succ,mul_comm] using h
  have pow (n : ℕ) : (2:ℕ)^(k+k+n)=u*u*2^n := by simp only [u,pow_add]
  have ux : 2^s ≤ 10*p*u := by
    apply Nat.le_of_mul_le_mul_right _ pos
    change 2^s*p ≤ 10*p^2*u at disc
    nlinarith only [disc]
  have bottom : k+k+2<s := by
    by_contra! ne
    have h:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at h
    nlinarith only [h,gap,Nat.mul_self_le_mul_self lo]
  have top : s<k+k+5 := by
    by_contra! ne
    have h:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at h
    have uz : 0<u := by dsimp [u]; positivity
    nlinarith only [h,ux,Nat.mul_lt_mul_of_pos_right hi uz,sq_nonneg (u:ℤ)]
  have cases : s=k+k+3 ∨ s=k+k+4 := by omega
  refine ⟨cases,?_⟩
  have z : (u:ℚ)≠0 := by dsimp [u]; positivity
  rcases cases with rfl|rfl
  · refine ⟨5/4,Or.inl rfl,?_⟩
    rw [pow,pow_succ]
    change ((5*(u*2)*p:ℕ):ℚ)/((u*u*2^3:ℕ):ℚ)=_
    push_cast
    field_simp
    ring
  · refine ⟨5/8,Or.inr rfl,?_⟩
    rw [pow,pow_succ]
    change ((5*(u*2)*p:ℕ):ℚ)/((u*u*2^4:ℕ):ℚ)=_
    push_cast
    field_simp
    ring

end OMA.ResidualGaussian

/- Two explicit windows for the abundances of complementary Gaussian subforests. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem margins20 {m l : ℕ} (idx : m=2*l+1) (big : 80≤l) :
    (999999999999999999999*2^m≤1000000000000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 1000000000000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤1000000000000000000001*2^m) ∧
    (999999999999999999999*2^m≤1000000000000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 1000000000000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤1000000000000000000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

theorem window20 {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 999999999999999999999*X≤1000000000000000000000*C) (upper : 1000000000000000000000*C≤1000000000000000000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/100000000000000000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 999999999999999999999*(X:ℚ)≤1000000000000000000000*C := by exact_mod_cast lower
  have u : 1000000000000000000000*(C:ℚ)≤1000000000000000000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]


theorem left_window20 {m l i e : ℕ} (idx : m=2*l+1) (large : 80≤l)
    (_ep : 0<e) (ix : m=i+Nat.log 2 e) {L : Finset ℕ} (pr : ∀q∈L,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q)) :
    |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/100000000000000000000 := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  obtain ⟨lo,hi⟩:=(margins20 idx large).1
  change 999999999999999999999*2^m≤1000000000000000000000*F at lo
  have fp : 0<F := by have:=Nat.two_pow_pos m; omega
  have limit : e≤2*(2:ℕ)^(Nat.log 2 e) := by
    have z:=Nat.lt_pow_succ_log_self (by decide : 1<2) e
    rw [pow_succ] at z
    omega
  apply window20 (k:=2^Nat.log 2 e) (b:=e) pr fp (by positivity) limit lo hi
  change F*(∏q∈L,(q+1))=_ at eq
  rw [show (2:ℕ)^m=2^i*2^Nat.log 2 e by rw [←pow_add,←ix]]
  linear_combination (2^Nat.log 2 e)*eq

theorem right_window20 {m l i d e s : ℕ} (idx : m=2*l+1) (large : 80≤l)
    (ix : m=i+Nat.log 2 e) (sk : s+i≤2*m+1)
    (limit : 5*2^(Nat.log 2 e+1)*(d/e)≤2*2^s)
    {R : Finset ℕ} (pr : ∀q∈R,q.Prime)
    (eq : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) :
    |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/100000000000000000000 := by
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have gs:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  have g : G=5*(G/5) := (Nat.mul_div_cancel' gs).symm
  obtain ⟨lo,hi⟩:=(margins20 idx large).2
  change 999999999999999999999*2^m≤1000000000000000000000*G at lo
  have gp : 0<G := by have:=Nat.two_pow_pos m; omega
  apply window20 (k:=2^s) (b:=5*2^(Nat.log 2 e+1)*(d/e)) pr gp (by positivity) limit lo hi
  change (G/5)*(∏q∈R,(q+1))=_ at eq
  have shift : (2:ℕ)^s*2^(2*m+1-s-i)=2^m*2^(Nat.log 2 e+1) := by
    rw [←pow_add,←pow_add]; congr 1; omega
  calc _ = 5*2^s*((G/5)*(∏q∈R,(q+1))) := by
              conv_lhs => rw [g]
              ring
       _ = (2^s*2^(2*m+1-s-i))*(5*(d/e)*(∏q∈R,q)) := by rw [eq]; ring
       _ = _ := by rw [shift]; ring

end OMA.ResidualGaussian

/- Every charged ordinary forest contains a pure subforest with an explicit cost for each core prime. -/
namespace OMA.ResidualGaussian
open Finset

theorem general_tail {c C t : ℕ} {P : Finset ℕ} (oc : Odd c)
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    ∃Q⊆P, (∃K,K*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) ∧
    (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ)))*
        ∏r∈c.primeFactors,((r:ℚ)/(r-1:ℚ))^(c.factorization r) := by
  obtain ⟨Q,sub,closed,_,_,cost⟩:=OMA.CoreTailSplit.split oc.pos ord flat
  refine ⟨Q,sub,?_,cost⟩
  let W:=∏q∈Q,(q+1)
  have avoid {r : ℕ} (rp : r.Prime) (r2 : r≠2) (outside : r∉Q) : ¬r∣W := by
    intro dv
    obtain ⟨q,qm,h⟩:=(rp.prime.dvd_finsetProd_iff _).mp dv
    exact outside (closed q qm r rp r2 h)
  have cW : c.Coprime W := Nat.coprime_of_dvd (fun r rp rc=>avoid rp
    (fun eq=>Nat.not_even_iff_odd.mpr oc ((even_iff_two_dvd).2 (eq ▸ rc)))
    (fun mem=>(ord r (sub mem)).2.2 rc))
  have cop : W.Coprime (c*(∏q∈P\Q,q)) := cW.symm.mul_right (Nat.Coprime.prod_right (fun r h=>
    ((ord r (mem_sdiff.mp h).1).1.coprime_iff_not_dvd.mpr (avoid (ord r (mem_sdiff.mp h).1).1
      (ord r (mem_sdiff.mp h).1).2.1 (mem_sdiff.mp h).2)).symm))
  have dvd : W∣(2^t*(∏q∈Q,q))*(c*(∏q∈P\Q,q)) := by
    have eq : (2^t*(∏q∈Q,q))*(c*(∏q∈P\Q,q))=2^t*c*(∏q∈P,q) := by
      rw [←prod_sdiff sub (f:=fun q:ℕ=>q)]
      ring
    rw [eq,←flat]
    exact dvd_mul_of_dvd_right (prod_dvd_prod_of_subset Q P (fun q:ℕ=>q+1) sub) _
  obtain ⟨K,dK⟩:=cop.dvd_of_dvd_mul_right dvd
  exact ⟨K,by simpa only [W,mul_comm] using dK.symm⟩

end OMA.ResidualGaussian

/- A pair of comparable odd charges has nearly the same two Gaussian scales as an equal split. -/
namespace OMA.ResidualGaussian

theorem neighboring_scale {e f s : ℕ} (ep : 0<e)
    (near1 : 999999999999999999*e≤1000000000000000000*f)
    (near2 : 1000000000000000000*f≤1000000000000000001*e)
    (gap : 5*(e*f)<2^s) (disc : 2^s*e≤10*(e*f)*2^Nat.log 2 e) :
    ∃t:ℚ,(t=5/4 ∨ t=5/8) ∧
      |((5*2^(Nat.log 2 e+1)*f:ℕ):ℚ)/(2^s:ℕ)-t*((e:ℚ)/(2^(Nat.log 2 e):ℕ))|≤1/100000000000000000 := by
  let k:=Nat.log 2 e
  let u:ℕ:=2^k
  have pos : 0<u := by dsimp [u]; positivity
  have lo : u≤e := Nat.pow_log_le_self _ ep.ne'
  have hi : e<2*u := by simpa only [k,u,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) e
  have pow (n : ℕ) : (2:ℕ)^(k+k+n)=u*u*2^n := by simp only [u,pow_add]
  have ux : 2^s≤10*f*u := Nat.le_of_mul_le_mul_right (show 2^s*e≤10*f*u*e by
    simpa only [mul_assoc,mul_left_comm,mul_comm,k,u] using disc) ep
  have lower : k+k+2<s := by
    by_contra! ne
    have z:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at z
    have near:=Nat.mul_le_mul_right e near1
    nlinarith only [z,gap,near,Nat.mul_self_le_mul_self lo]
  have upper : s<k+k+5 := by
    by_contra! ne
    have z:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at z
    have a:=Nat.mul_le_mul_right u near2
    have b:=Nat.mul_lt_mul_of_pos_right hi pos
    nlinarith only [z,ux,a,b]
  have cases : s=k+k+3 ∨ s=k+k+4 := by omega
  have h1 : (999999999999999999:ℚ)*e≤1000000000000000000*f := by exact_mod_cast near1
  have h2 : (1000000000000000000:ℚ)*f≤1000000000000000001*e := by exact_mod_cast near2
  have hu : (0:ℚ)<u := by exact_mod_cast pos
  have he : (e:ℚ)<2*u := by exact_mod_cast hi
  have close : |(f:ℚ)/(u:ℚ)-(e:ℚ)/(u:ℚ)| ≤ 1/500000000000000000 := by
    rw [←sub_div,abs_div,abs_of_pos hu,div_le_iff₀ hu,abs_le]
    constructor <;> linarith
  have ratio (n : ℕ) (t : ℚ) (eq : t*(2:ℚ)^n=10) :
      ((5*2^(k+1)*f:ℕ):ℚ)/((2^(k+k+n):ℕ):ℚ)=t*((f:ℚ)/(u:ℚ)) := by
    rw [pow,pow_succ]
    change ((5*(u*2)*f:ℕ):ℚ)/((u*u*2^n:ℕ):ℚ)=_
    push_cast
    field_simp
    nlinarith only [congrArg (fun x:ℚ=>x*(u:ℚ)*(u:ℚ)*(f:ℚ)) eq,
      congrArg (fun x:ℚ=>x*(u:ℚ)*(f:ℚ)) eq,congrArg (fun x:ℚ=>x*(f:ℚ)) eq]
  obtain ⟨a,b⟩:=abs_le.mp close
  rcases cases with rfl|rfl
  · refine ⟨5/4,Or.inl rfl,?_⟩
    rw [ratio 3 (5/4) (by norm_num),abs_le]
    constructor <;> linarith
  · refine ⟨5/8,Or.inr rfl,?_⟩
    rw [ratio 4 (5/8) (by norm_num),abs_le]
    constructor <;> linarith

end OMA.ResidualGaussian

/- A gap for two disjoint pure-forest ratios excludes equal charges with small total forest cost. -/
namespace OMA.ResidualGaussian
open Finset

private theorem rough_floor {S P : Finset ℕ} (incl : S⊆P) : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) S ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P := by
  apply Finset.prod_le_prod_of_subset_of_one_le incl
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

private theorem rough_window {x a b aa bb t : ℚ}
    (left : |a-x|≤1/100000000000000000000) (right : |b-t*x|≤2/100000000000000000)
    (one : 1≤aa) (a0 : aa≤a) (b0 : bb≤b)
    (ua : a≤aa*(50000000000000001/50000000000000000))
    (ub : b≤bb*(50000000000000001/50000000000000000)) (scale : t=5/4 ∨ t=5/8) :
    (t-1/1000000000000000)*aa≤bb ∧ bb≤(t+1/1000000000000000)*aa := by
  obtain ⟨l1,l2⟩:=abs_le.mp left
  obtain ⟨r1,r2⟩:=abs_le.mp right
  rcases scale with rfl|rfl <;> constructor <;> linarith

theorem near_charge_obstruction
    (gap_pair : ∀{L R : Finset ℕ} {U V b h : ℕ},Disjoint L R →
      (∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) → (∀q∈R,q.Prime ∧ q≠2 ∧ q≠5) →
      U*(∏q∈L,(q+1))=2^b*(∏q∈L,q) → V*(∏q∈R,(q+1))=2^h*(∏q∈R,q) →
      ∀t:ℚ,(t=5/4 ∨ t=5/8) → (t-1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R →
        (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R ≤ (t+1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L → False)
    {d e m l s i : ℕ} {L R : Finset ℕ} (oe : Odd e) (ofr : Odd (d/e)) (ed : e∣d)
    (cost : (∏r∈e.primeFactors,((r:ℚ)/(r-1:ℚ))^(e.factorization r))≤50000000000000001/50000000000000000)
    (costR : (∏r∈(d/e).primeFactors,((r:ℚ)/(r-1:ℚ))^((d/e).factorization r))≤50000000000000001/50000000000000000)
    (idx : m=2*l+1) (big : 80≤l) (room : s+i≤2*m+1) (gap : 5*d<2^s)
    (ix : m=i+Nat.log 2 e) (target : ∃t:ℚ,(t=5/4 ∨ t=5/8) ∧
      |((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)-t*((e:ℚ)/(2^(Nat.log 2 e):ℕ))|≤1/100000000000000000) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) : False := by
  have ep:=oe.pos
  have qr : d/e∣d := ⟨e,(Nat.div_mul_cancel ed).symm⟩
  have pr {z : ℕ} (zd : z∣d) (q : ℕ) (h : q∈L∪R) : q.Prime ∧ q≠2 ∧ ¬q∣z :=
    ⟨(ord q h).1,(ord q h).2.1,fun v=>(ord q h).2.2.2 (v.trans zd)⟩
  obtain ⟨A,as,⟨K,ak⟩,au⟩:=general_tail oe (fun q h=>pr ed q (mem_union_left R h)) left
  obtain ⟨B,bs,⟨J,bj⟩,bu⟩:=general_tail ofr (fun q h=>pr qr q (mem_union_right L h)) right
  obtain ⟨t,sc,delta⟩:=target
  have wl:=left_window20 idx big ep ix (fun q h=>(ord q (mem_union_left R h)).1) left
  have rlim : 5*2^(Nat.log 2 e+1)*(d/e)≤2*2^s := by
    have il:=Nat.mul_le_mul_right (d/e) (Nat.pow_log_le_self 2 ep.ne')
    rw [Nat.mul_div_cancel' ed] at il
    rw [pow_succ]
    nlinarith only [il,gap]
  have rr:=right_window20 (d:=d) (e:=e) idx big ix room rlim
    (fun q h=>(ord q (mem_union_right L h)).1) right
  have wr : |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R-t*((e:ℚ)/(2^(Nat.log 2 e):ℕ))| ≤ 2/100000000000000000 := by
    obtain ⟨a,b⟩:=abs_le.mp rr
    obtain ⟨c,h⟩:=abs_le.mp delta
    dsimp only
    rw [abs_le]
    constructor <;> linarith
  have one (X : Finset ℕ) : 1 ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) X := one_le_prod (fun q _=>le_add_of_nonneg_right (by positivity))
  obtain ⟨low,high⟩:=rough_window wl wr (one A) (rough_floor as) (rough_floor bs)
    (au.trans (mul_le_mul_of_nonneg_left cost (zero_le_one.trans (one A))))
    (bu.trans (mul_le_mul_of_nonneg_left costR (zero_le_one.trans (one B)))) sc
  have good (q : ℕ) (h : q∈L∪R) := And.intro (ord q h).1 (And.intro (ord q h).2.1 (ord q h).2.2.1)
  exact gap_pair (dis.mono as bs) (fun q h=>good q (mem_union_left R (as h)))
    (fun q h=>good q (mem_union_right L (bs h))) ak bj t sc low high

end OMA.ResidualGaussian

/- An adjacent pair of large prime charges forces an explicit exponent cutoff.
The hypothesis on pure forests is certified separately for each of its two ratios. -/
namespace OMA.ResidualGaussian
open Finset

section
variable (gaps : ∀{L R : Finset ℕ} {U V b h : ℕ},Disjoint L R →
      (∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) → (∀q∈R,q.Prime ∧ q≠2 ∧ q≠5) →
      U*(∏q∈L,(q+1))=2^b*(∏q∈L,q) → V*(∏q∈R,(q+1))=2^h*(∏q∈R,q) →
      ∀t:ℚ,(t=5/4 ∨ t=5/8) → (t-1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R →
        (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R ≤ (t+1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L → False)

private theorem adjacent_parts {p q d e : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pbig : 100000000000000000≤p) (order : p≤q)
    (adj : 1000000000000000000*q≤1000000000000000001*p)
    (dp : d=p*q) (ed : e∣d) (one : 1<e) (proper : e<d) :
    e.Prime ∧ (d/e).Prime ∧ 100000000000000000≤e ∧ 100000000000000000≤d/e ∧
    999999999999999999*e≤1000000000000000000*(d/e) ∧
    1000000000000000000*(d/e)≤1000000000000000001*e := by
  subst d
  obtain ⟨v,w,hv,hw,eq⟩:=exists_dvd_and_dvd_of_dvd_mul ed
  have side : e=p ∨ e=q := by
    rcases (Nat.dvd_prime pp).mp hv with v1|vp <;> rcases (Nat.dvd_prime qp).mp hw with w1|wq <;> simp_all
  rcases side with rfl|rfl
  · rw [Nat.mul_div_cancel_left _ pp.pos]
    exact ⟨pp,qp,pbig,pbig.trans order,by omega,adj⟩
  · rw [Nat.mul_div_cancel _ qp.pos]
    exact ⟨qp,pp,pbig.trans order,pbig,by omega,by omega⟩

private theorem prime_cost {p : ℕ} (pp : p.Prime) (big : 100000000000000000≤p) :
    (∏r∈p.primeFactors,((r:ℚ)/(r-1:ℚ))^(p.factorization r)) ≤
      50000000000000001/50000000000000000 := by
  have h : (100000000000000000:ℚ)≤p := by exact_mod_cast big
  simpa only [pp.primeFactors,Finset.prod_singleton,pp.factorization_self,pow_one] using
    (show (p:ℚ)/(p-1)≤50000000000000001/50000000000000000 from
      (div_le_iff₀ (by linarith)).mpr (by linarith))

include gaps in
theorem no_adjacent_late {m l s d e i : ℕ} {L R : Finset ℕ}
    (idx : m=2*l+1) (big : 80≤l) (span : 32*d^2≤2^l)
    (gx : 5*d<2^s) (ux : 2^s<10*d) (ed : e∣d) (one : 1<e) (lt : e<d)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*d*2^Nat.log 2 e) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (dp : d=p*q) (pbig : 100000000000000000≤p) (order : p≤q)
    (adj : 1000000000000000000*q≤1000000000000000001*p) : False := by
  obtain ⟨ep,fp,eb,fb,ne1,ne2⟩:=adjacent_parts pp qp pbig order adj dp ed one lt
  have cap : 10*d≤32*d^2 := by nlinarith only [Nat.le_mul_self d]
  have sl : s≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ux.le.trans (cap.trans span))
  have eq : e*(d/e)=d := Nat.mul_div_cancel' ed
  have targ:=neighboring_scale ep.pos ne1 ne2 (by simpa only [eq] using gx) (by simpa only [eq] using disc)
  have room : s+i≤2*m+1 := by omega
  exact near_charge_obstruction (d:=d) (s:=s) @gaps (ep.odd_of_ne_two (by omega)) (fp.odd_of_ne_two (by omega)) ed
    (prime_cost ep eb) (prime_cost fp fb) idx big room gx ix targ dis ord left right


end
end OMA.ResidualGaussian

/- Grid intervals for a prime charge near a terminal pure-forest prefix.
Each endpoint inequality is necessary for a prime at its fixed dyadic scale. -/
namespace OMA.ResidualGaussian
open Finset

private theorem grid_end {p u t z bound eps : ℚ} (pp : 1<p) (up : 0<u)
    (scale : 0<t) (ee : 0≤eps)
    (win : t*(p/u)≤z+eps) (tail : z≤bound*(p/(p-1))) :
    p≤1+((bound+eps)/t)*u := by
  have add : t*(p/u)≤bound*(p/(p-1))+eps := by linarith only [win,tail]
  have mult:=mul_le_mul_of_nonneg_right add (show 0≤u*(p-1) by positivity)
  have leq : t*p*(p-1)≤(bound*p+eps*(p-1))*u := by
    have nz : p-1≠0 := by linarith
    have e1 : t*(p/u)*(u*(p-1))=t*p*(p-1) := by field_simp [up.ne']
    have e2 : (bound*(p/(p-1))+eps)*(u*(p-1))=(bound*p+eps*(p-1))*u := by field_simp [nz]
    rwa [e1,e2] at mult
  have epsn := mul_nonneg ee up.le
  have divi : t*(p-1)≤(bound+eps)*u :=
    (le_of_mul_le_mul_right (a:=p) (by nlinarith only [leq,epsn])
       (show 0<p by linarith))
  have aux : p-1≤(bound+eps)*u/t := (le_div_iff₀ scale).mpr (by linarith)
  rw [div_mul_eq_mul_div]
  linarith

private theorem grid_start {p u t z bound eps : ℚ} (up : 0<u) (scale : 0<t)
    (win : z≤t*(p/u)+eps) (floor : bound≤z) : ((bound-eps)/t)*u≤p := by
  have small : (bound-eps)/t≤p/u := (div_le_iff₀ scale).mpr (by linarith)
  exact (le_div_iff₀ up).mp small

theorem prime_grid_intervals {p u : ℕ} {t eps lm rm x y llo rlo lhi rhi : ℚ}
    (prime : 1<p) (pos : 0<u) (scale : 0<t) (ee : 0≤eps)
    (left : |lm-(p:ℚ)/(u:ℚ)|≤eps) (right : |rm-t*((p:ℚ)/(u:ℚ))|≤eps)
    (lf : llo≤x) (lx : x≤lm) (rf : rlo≤y) (ry : y≤rm)
    (lc : lm≤x*((p:ℚ)/(p-1:ℚ))) (rc : rm≤y*((p:ℚ)/(p-1:ℚ))) :
    (x≤lhi → ((rlo-eps)/t)*(u:ℚ)≤p ∧ (p:ℚ)≤1+(lhi+eps)*(u:ℚ)) ∧
    (y≤rhi → (llo-eps)*(u:ℚ)≤p ∧ (p:ℚ)≤1+((rhi+eps)/t)*(u:ℚ)) := by
  have hp : (1:ℚ)<p := by exact_mod_cast prime
  have hu : (0:ℚ)<u := by exact_mod_cast pos
  obtain ⟨la,lb⟩:=abs_le.mp left
  obtain ⟨ra,rb⟩:=abs_le.mp right
  have cpos : (0:ℚ)≤p/(p-1:ℚ) := by positivity
  constructor
  · intro fin
    refine ⟨grid_start hu scale (by linarith : rm≤t*((p:ℚ)/(u:ℚ))+eps) (rf.trans ry),?_⟩
    simpa only [div_one] using grid_end hp hu (by norm_num : (0:ℚ)<1) ee
      (by linarith : 1*((p:ℚ)/(u:ℚ))≤lm+eps) (lc.trans (mul_le_mul_of_nonneg_right fin cpos))
  · intro fin
    refine ⟨?_,grid_end hp hu scale ee (by linarith : t*((p:ℚ)/(u:ℚ))≤rm+eps)
      (rc.trans (mul_le_mul_of_nonneg_right fin cpos))⟩
    simpa only [div_one] using grid_start hu (by norm_num : (0:ℚ)<1)
      (by linarith : lm≤1*((p:ℚ)/(u:ℚ))+eps) (lf.trans lx)

end OMA.ResidualGaussian

/- A checked row either constrains the prime to an explicit dyadic interval
or extends one of the disjoint pure-forest prefixes. -/
namespace OMA.GaussianGrid
open Finset

private theorem one_step {Q P F : Finset ℕ} {b B C t : ℕ} {kids : List ℕ} {low : ℚ}
    (pr : ∀q∈Q,q.Prime ∧ q≠2) (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
    (off : ∀q∈Q,q∉F) (lower : low ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q) (pref : Q.filter (·≤b)=P)
    (rise : b≤B) (n3 : 3≤(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B) (cut : 2^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B≤B) (small : (fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) P B<low)
    (cert : ∀I∈((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
      b<q → q≤B → q∉F → q∉kids.toFinset → ¬q.Prime) :
    ∃q∈kids,Q.filter (·≤q)=insert q P := by
  let n:=(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B
  have go:=OMA.MultiPrimePrefix.branch (d:=1) (J:=Nat.log 2 (B+1)) (R:=kids.toFinset) (B:=B)
    (b:=b) (by decide) (fun q h=>⟨(pr q h).1,(pr q h).2,(pr q h).1.not_dvd_one⟩)
    (by simpa using flat) off lower pref (A:=(fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P) rfl (rem:=1) (by simp)
    rise (show Odd ((fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B) from ⟨_,rfl⟩) n3 cut le_rfl (by simpa  using small) (by
      intro I h δ hd j hj q bq qB nf nk
      have d1 : δ=1 := Nat.eq_one_of_dvd_one (Nat.mem_divisors.mp hd).1
      subst δ
      have qq : q=2^j*(∏r∈I,r)-1 := by simp [q]
      rw [qq] at bq qB nf nk ⊢
      exact cert I h j hj bq qB nf nk)
  simpa using go

private theorem sub_mass {a : ℕ} {P Q : Finset ℕ} (pref : Q.filter (·≤a)=P) : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q := by
  subst P
  apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset ..)
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)




theorem extend {L R : Finset ℕ} {C D i j p u : ℕ} {t eps lm rm : ℚ}
    (pp : 1<p) (up : 0<u) (tp : 0<t) (eps0 : 0≤eps) (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (wl : |lm-(p:ℚ)/(u:ℚ)|≤eps) (wr : |rm-t*((p:ℚ)/(u:ℚ))|≤eps)
    (lf : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L≤lm) (rf : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R≤rm)
    (lc : lm≤((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L)*((p:ℚ)/(p-1:ℚ))) (rc : rm≤((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R)*((p:ℚ)/(p-1:ℚ)))
    {s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))} {r : (ℕ × List ℕ)} (valid : (fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      side.1≤B ∧ 3≤(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B ∧ 2^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B≤B ∧
        ∀I∈((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
          side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
  ) s r) (m : (fun (L R : Finset ℕ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) => L.filter (· ≤ s.1.1)=s.1.2 ∧ R.filter (· ≤ s.2.1)=s.2.2) L R s) :
    (fun (p u : ℕ) (t eps : ℚ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then
        (((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.1.2 (r.1/2)+eps)*u
      else
        ((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+(((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.2.2 (r.1/2)+eps)/t)*u
  ) p u t eps s r ∨ ∃z∈(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
  ) s r,(fun (L R : Finset ℕ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) => L.filter (· ≤ s.1.1)=s.1.2 ∧ R.filter (· ≤ s.2.1)=s.2.2) L R z := by
  obtain ⟨ml,mr⟩:=m
  have cl : s.1.2⊆L := ml ▸ filter_subset ..
  have cr : s.2.2⊆R := mr ▸ filter_subset ..
  have gates:=OMA.ResidualGaussian.prime_grid_intervals (lhi:=(fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.1.2 (r.1/2))
    (rhi:=(fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.2.2 (r.1/2)) pp up tp eps0 wl wr (sub_mass ml) lf (sub_mass mr) rf lc rc
  by_cases go : r.1%2=0
  · simp only [if_pos go] at valid
    obtain ⟨rise,n3,cut,next⟩:=valid
    rcases le_or_gt ((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L) ((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.1.2 (r.1/2)) with fin|more
    · exact Or.inl (by simpa only [if_pos go] using gates.1 fin)
    · have off (q : ℕ) (h : q∈L) : q∉insert 5 s.2.2 := by
        simpa only [mem_insert,not_or] using And.intro (lp q h).2.2 (fun y=>Finset.disjoint_left.mp dis h (cr y))
      obtain ⟨q,qm,eq⟩:=one_step (fun q h=>⟨(lp q h).1,(lp q h).2.1⟩) leq off le_rfl ml rise n3 cut more next
      exact Or.inr ⟨((q,insert q s.1.2),s.2),by simp only [if_pos go]; exact List.mem_map_of_mem qm,⟨eq,mr⟩⟩
  · simp only [if_neg go] at valid
    obtain ⟨rise,n3,cut,next⟩:=valid
    rcases le_or_gt ((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R) ((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.2.2 (r.1/2)) with fin|more
    · exact Or.inl (by simpa only [if_neg go] using gates.2 fin)
    · have off (q : ℕ) (h : q∈R) : q∉insert 5 s.1.2 := by
        simpa only [mem_insert,not_or] using And.intro (rp q h).2.2 (fun y=>Finset.disjoint_left.mp dis (cl y) h)
      obtain ⟨q,qm,eq⟩:=one_step (fun q h=>⟨(rp q h).1,(rp q h).2.1⟩) req off le_rfl mr rise n3 cut more next
      exact Or.inr ⟨(s.1,(q,insert q s.2.2)),by simp only [if_neg go]; exact List.mem_map_of_mem qm,⟨ml,eq⟩⟩

end OMA.GaussianGrid

/- Unlisted prime charges would have to extend a pair of pure forests past every checked row. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianGrid

set_option maxHeartbeats 1000000 in
theorem grid_membership {L R : Finset ℕ} {C D i j p u : ℕ} {t eps : ℚ} {allowed : List ℕ}
    (grid : p∉allowed → ∀Good : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))→Prop,
      (∀s,Good s→p∉s.1.2 ∧ p∉s.2.2) →
      (∀s r,(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      side.1≤B ∧ 3≤(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B ∧ 2^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B≤B ∧
        ∀I∈((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
          side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
  ) s r→Good s→(fun (p u : ℕ) (t eps : ℚ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then
        (((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.1.2 (r.1/2)+eps)*u
      else
        ((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+(((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.2.2 (r.1/2)+eps)/t)*u
  ) p u t eps s r ∨ ∃z∈(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
  ) s r,Good z) →
      ¬Good ((2,∅),(2,∅)))
    (pp : p.Prime) (p2 : p≠2) (up : 0<u) (tp : 0<t) (ep : 0≤eps) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p)
    (left : C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q)) (right : D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q))
    (wl : |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L-(p:ℚ)/(u:ℚ)|≤eps) (wr : |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R-t*((p:ℚ)/(u:ℚ))|≤eps) : p∈allowed := by
  by_contra no
  have pr (q : ℕ) (h : q∈L∪R) := And.intro (ord q h).1 (And.intro (ord q h).2.1 (ord q h).2.2.2)
  obtain ⟨A,as,⟨K,ak⟩,au⟩:=prime_tail pp p2 (fun q h=>pr q (mem_union_left R h)) left
  obtain ⟨B,bs,⟨J,bj⟩,bu⟩:=prime_tail pp p2 (fun q h=>pr q (mem_union_right L h)) right
  have pref (q : ℕ) (h : q∈L∪R) := And.intro (ord q h).1 (And.intro (ord q h).2.1 (ord q h).2.2.1)
  have mono {X Y : Finset ℕ} (sub : X⊆Y) : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) X ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Y := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  apply grid no ((fun (L R : Finset ℕ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) => L.filter (· ≤ s.1.1)=s.1.2 ∧ R.filter (· ≤ s.2.1)=s.2.2) A B) _ _
  · have empty (P : Finset ℕ) (hp : P⊆L∪R) : P.filter (·≤2)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q h
      obtain ⟨qm,le⟩:=mem_filter.mp h
      have low:=(ord q (hp qm)).1.two_le
      have n2:=(ord q (hp qm)).2.1
      omega
    exact ⟨empty A (as.trans subset_union_left),empty B (bs.trans subset_union_right)⟩
  · rintro s ⟨ml,mr⟩
    refine ⟨?_,?_⟩
    · intro h
      exact (ord p (mem_union_left R (as (filter_subset _ _ (ml ▸ h))))).2.2.2 dvd_rfl
    · intro h
      exact (ord p (mem_union_right L (bs (filter_subset _ _ (mr ▸ h))))).2.2.2 dvd_rfl
  · intro s r valid live
    exact OMA.GaussianGrid.extend pp.one_lt up tp ep (dis.mono as bs)
      (fun q h=>pref q (mem_union_left R (as h))) (fun q h=>pref q (mem_union_right L (bs h)))
      ak bj wl wr (mono as) (mono bs) au bu valid live

end OMA.ResidualGaussian

/- An exhaustive charged-grid certificate excludes every late prime-square split. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianGrid



private theorem scale_value (k n p : ℕ) :
    ((5*2^(k+1)*p:ℕ):ℚ)/(2^(2*k+n):ℕ)=
      (10/(2:ℚ)^n)*((p:ℚ)/(2^k:ℕ)) := by
  rw [show 2*k=k+k by omega,pow_add (2:ℕ) (k+k) n,pow_add (2:ℕ) k k,pow_succ]
  push_cast
  field_simp
  ring

private theorem finish_square {n den : ℕ} {listed : List ℕ}
    (grid : (fun (n den : ℕ) (allowed : List ℕ) => 
    ∀{p k : ℕ},p.Prime → 3≤p → p<100000000000000000 → k≤56 → 2^k≤p ∧ p<2^(k+1) →
        5*p^2<2^(2*k+n) ∧ 2^(2*k+n)<10*p^2 ∧ 2^(2*k+n)≤10*p*2^k →
        p∉allowed → ∀Good : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))→Prop, (∀s,Good s→p∉s.1.2 ∧ p∉s.2.2) →
        (∀s r,(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      side.1≤B ∧ 3≤(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B ∧ 2^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B≤B ∧
        ∀I∈((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
          side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
  ) s r→Good s→(fun (p u : ℕ) (t eps : ℚ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then
        (((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.1.2 (r.1/2)+eps)*u
      else
        ((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+(((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.2.2 (r.1/2)+eps)/t)*u
  ) p (2^k) (5/(den:ℚ)) (1/100000000000000000000) s r ∨
          ∃z∈(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
  ) s r,Good z) → ¬Good ((2,∅),(2,∅))
  ) n den listed) (exc : (fun (den : ℕ) (allowed : List ℕ) => 
    ∀{p C D i j : ℕ} {L R : Finset ℕ},p∈allowed → p.Prime →
        (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p) →
        C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q) →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L-(p:ℚ)/(2^(Nat.log 2 p):ℕ)|≤1/100000000000000000000 →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R-(5/(den:ℚ))*((p:ℚ)/(2^(Nat.log 2 p):ℕ))|≤1/100000000000000000000 → False
  ) den listed)
    {p C D i j : ℕ} {L R : Finset ℕ} (pp : p.Prime) (p3 : 3≤p) (small : p<100000000000000000)
    (dy : 2^Nat.log 2 p≤p ∧ p<2^(Nat.log 2 p+1))
    (bound : 5*p^2<2^(2*Nat.log 2 p+n) ∧ 2^(2*Nat.log 2 p+n)<10*p^2 ∧
      2^(2*Nat.log 2 p+n)≤10*p*2^Nat.log 2 p)
    (sc : 10/(2:ℚ)^n=5/(den:ℚ)) (denpos : 0<den)
    (dis : Disjoint L R) (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p)
    (left : C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q)) (right : D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q))
    (wl : |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L-(p:ℚ)/(2^(Nat.log 2 p):ℕ)|≤1/100000000000000000000)
    (wr : |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R-((5*2^(Nat.log 2 p+1)*p:ℕ):ℚ)/(2^(2*Nat.log 2 p+n):ℕ)|≤1/100000000000000000000) : False := by
  have kb : Nat.log 2 p≤56 := by
    by_contra! h
    have z : 2^57≤2^Nat.log 2 p := Nat.pow_le_pow_right (by decide : 0<2) h
    norm_num at z
    omega
  rw [scale_value,sc] at wr
  have mem:=grid_membership (grid pp p3 small kb dy bound) pp (by omega) (by positivity)
    (by positivity) (by norm_num) dis ord left right wl wr
  exact exc mem pp ord left right wl wr

set_option maxHeartbeats 1400000 in
theorem no_small_square_late {A B : List ℕ} (g4 : (fun (n den : ℕ) (allowed : List ℕ) => 
    ∀{p k : ℕ},p.Prime → 3≤p → p<100000000000000000 → k≤56 → 2^k≤p ∧ p<2^(k+1) →
        5*p^2<2^(2*k+n) ∧ 2^(2*k+n)<10*p^2 ∧ 2^(2*k+n)≤10*p*2^k →
        p∉allowed → ∀Good : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))→Prop, (∀s,Good s→p∉s.1.2 ∧ p∉s.2.2) →
        (∀s r,(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      side.1≤B ∧ 3≤(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B ∧ 2^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B≤B ∧
        ∀I∈((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
          side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
  ) s r→Good s→(fun (p u : ℕ) (t eps : ℚ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then
        (((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.1.2 (r.1/2)+eps)*u
      else
        ((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+(((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.2.2 (r.1/2)+eps)/t)*u
  ) p (2^k) (5/(den:ℚ)) (1/100000000000000000000) s r ∨
          ∃z∈(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
  ) s r,Good z) → ¬Good ((2,∅),(2,∅))
  ) 3 4 A) (g8 : (fun (n den : ℕ) (allowed : List ℕ) => 
    ∀{p k : ℕ},p.Prime → 3≤p → p<100000000000000000 → k≤56 → 2^k≤p ∧ p<2^(k+1) →
        5*p^2<2^(2*k+n) ∧ 2^(2*k+n)<10*p^2 ∧ 2^(2*k+n)≤10*p*2^k →
        p∉allowed → ∀Good : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))→Prop, (∀s,Good s→p∉s.1.2 ∧ p∉s.2.2) →
        (∀s r,(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      side.1≤B ∧ 3≤(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B ∧ 2^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B≤B ∧
        ∀I∈((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
          side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
  ) s r→Good s→(fun (p u : ℕ) (t eps : ℚ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then
        (((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.1.2 (r.1/2)+eps)*u
      else
        ((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+(((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.2.2 (r.1/2)+eps)/t)*u
  ) p (2^k) (5/(den:ℚ)) (1/100000000000000000000) s r ∨
          ∃z∈(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
  ) s r,Good z) → ¬Good ((2,∅),(2,∅))
  ) 4 8 B)
    (a4 : (fun (den : ℕ) (allowed : List ℕ) => 
    ∀{p C D i j : ℕ} {L R : Finset ℕ},p∈allowed → p.Prime →
        (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p) →
        C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q) →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L-(p:ℚ)/(2^(Nat.log 2 p):ℕ)|≤1/100000000000000000000 →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R-(5/(den:ℚ))*((p:ℚ)/(2^(Nat.log 2 p):ℕ))|≤1/100000000000000000000 → False
  ) 4 A) (a8 : (fun (den : ℕ) (allowed : List ℕ) => 
    ∀{p C D i j : ℕ} {L R : Finset ℕ},p∈allowed → p.Prime →
        (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p) →
        C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q) →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L-(p:ℚ)/(2^(Nat.log 2 p):ℕ)|≤1/100000000000000000000 →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R-(5/(den:ℚ))*((p:ℚ)/(2^(Nat.log 2 p):ℕ))|≤1/100000000000000000000 → False
  ) 8 B) {m l s p e i : ℕ} {L R : Finset ℕ}
    (pp : p.Prime) (small : p<100000000000000000) (p3 : 3≤p) (idx : m=2*l+1) (big : 80≤l)
    (sk : s+i≤2*m+1) (gx : 5*p^2<2^s) (ux : 2^s<10*p^2) (ed : e∣p^2) (one : 1<e) (lt : e<p^2)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*p^2*2^Nat.log 2 e) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p^2)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(p^2/e)*(∏q∈R,q)) : False := by
  have eq : e=p := by
    obtain ⟨v,le,ev⟩:=(Nat.dvd_prime_pow pp).mp ed
    interval_cases v
    · rw [pow_zero] at ev
      exact (one.not_ge ev.le).elim
    · simpa only [pow_one] using ev
    · exact (lt.ne ev).elim
  subst e
  have red : p^2/p=p := by rw [pow_two,Nat.mul_div_cancel _ pp.pos]
  have clean (q : ℕ) (h : q∈L∪R) : q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p :=
    ⟨(ord q h).1,(ord q h).2.1,(ord q h).2.2.1,fun dv=>(ord q h).2.2.2 (dv.trans (dvd_pow_self _ (by decide : 2≠0)))⟩
  have dy := And.intro (Nat.pow_log_le_self 2 pp.ne_zero) (Nat.lt_pow_succ_log_self (by decide : 1<2) p)
  have le : 5*2^(Nat.log 2 p+1)*p≤2*2^s := by
    have per:=Nat.mul_le_mul_right p dy.1
    rw [pow_succ]
    nlinarith only [per,gx]
  have wl:=left_window20 idx big pp.pos ix (fun q h=>(ord q (mem_union_left R h)).1) left
  have wr:=right_window20 idx big ix sk (by rw [red]; exact le) (fun q h=>(ord q (mem_union_right L h)).1) right
  rw [red] at wr right
  have upper : 2^s ≤ 10*p*2^Nat.log 2 p := by
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    nlinarith only [disc]
  obtain ⟨two,_⟩:=square_scale pp.pos gx disc
  rcases two with h|h
  · have hs : s=2*Nat.log 2 p+3 := by omega
    rw [hs] at gx ux upper wr
    exact finish_square g4 a4 pp p3 small dy ⟨gx,ux,upper⟩ (by norm_num) (by decide) dis clean left right wl wr
  · have hs : s=2*Nat.log 2 p+4 := by omega
    rw [hs] at gx ux upper wr
    exact finish_square g8 a8 pp p3 small dy ⟨gx,ux,upper⟩ (by norm_num) (by decide) dis clean left right wl wr

end OMA.ResidualGaussian

/- Exponent and support bounds for a fixed core whose normalized charge is any prime square. -/
namespace OMA.ResidualGaussian
open Finset
section
variable (gaps : ∀{L R : Finset ℕ} {U V b h : ℕ},Disjoint L R →
      (∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) → (∀q∈R,q.Prime ∧ q≠2 ∧ q≠5) →
      U*(∏q∈L,(q+1))=2^b*(∏q∈L,q) → V*(∏q∈R,(q+1))=2^h*(∏q∈R,q) →
      ∀t:ℚ,(t=5/4 ∨ t=5/8) → (t-1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R →
        (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R ≤ (t+1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L → False)

include gaps in
set_option maxHeartbeats 1400000 in
theorem no_prime_square_late {A B : List ℕ} (g4 : (fun (n den : ℕ) (allowed : List ℕ) => 
    ∀{p k : ℕ},p.Prime → 3≤p → p<100000000000000000 → k≤56 → 2^k≤p ∧ p<2^(k+1) →
        5*p^2<2^(2*k+n) ∧ 2^(2*k+n)<10*p^2 ∧ 2^(2*k+n)≤10*p*2^k →
        p∉allowed → ∀Good : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))→Prop, (∀s,Good s→p∉s.1.2 ∧ p∉s.2.2) →
        (∀s r,(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      side.1≤B ∧ 3≤(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B ∧ 2^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B≤B ∧
        ∀I∈((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
          side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
  ) s r→Good s→(fun (p u : ℕ) (t eps : ℚ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then
        (((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.1.2 (r.1/2)+eps)*u
      else
        ((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+(((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.2.2 (r.1/2)+eps)/t)*u
  ) p (2^k) (5/(den:ℚ)) (1/100000000000000000000) s r ∨
          ∃z∈(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
  ) s r,Good z) → ¬Good ((2,∅),(2,∅))
  ) 3 4 A) (g8 : (fun (n den : ℕ) (allowed : List ℕ) => 
    ∀{p k : ℕ},p.Prime → 3≤p → p<100000000000000000 → k≤56 → 2^k≤p ∧ p<2^(k+1) →
        5*p^2<2^(2*k+n) ∧ 2^(2*k+n)<10*p^2 ∧ 2^(2*k+n)≤10*p*2^k →
        p∉allowed → ∀Good : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))→Prop, (∀s,Good s→p∉s.1.2 ∧ p∉s.2.2) →
        (∀s r,(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      side.1≤B ∧ 3≤(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B ∧ 2^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B≤B ∧
        ∀I∈((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
          side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
  ) s r→Good s→(fun (p u : ℕ) (t eps : ℚ) (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then
        (((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.1.2 (r.1/2)+eps)*u
      else
        ((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+(((fun (P : Finset ℕ) (B : ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((((B:ℚ)+1)/((B:ℚ)-1))^((fun (P : Finset ℕ) => P.filter (fun q=>∀r∈P,¬q∣r+1)) P).card*(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B/(4*(2:ℚ)^(fun (B : ℕ) => 2*((Nat.log 2 B-1)/2)+1) B-3)))) s.2.2 (r.1/2)+eps)/t)*u
  ) p (2^k) (5/(den:ℚ)) (1/100000000000000000000) s r ∨
          ∃z∈(fun (s : ((ℕ × Finset ℕ) × (ℕ × Finset ℕ))) (r : (ℕ × List ℕ)) => 
    if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
  ) s r,Good z) → ¬Good ((2,∅),(2,∅))
  ) 4 8 B)
    (a4 : (fun (den : ℕ) (allowed : List ℕ) => 
    ∀{p C D i j : ℕ} {L R : Finset ℕ},p∈allowed → p.Prime →
        (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p) →
        C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q) →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L-(p:ℚ)/(2^(Nat.log 2 p):ℕ)|≤1/100000000000000000000 →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R-(5/(den:ℚ))*((p:ℚ)/(2^(Nat.log 2 p):ℕ))|≤1/100000000000000000000 → False
  ) 4 A) (a8 : (fun (den : ℕ) (allowed : List ℕ) => 
    ∀{p C D i j : ℕ} {L R : Finset ℕ},p∈allowed → p.Prime →
        (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p) →
        C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q) →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L-(p:ℚ)/(2^(Nat.log 2 p):ℕ)|≤1/100000000000000000000 →
        |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R-(5/(den:ℚ))*((p:ℚ)/(2^(Nat.log 2 p):ℕ))|≤1/100000000000000000000 → False
  ) 8 B) {m l s d e i : ℕ} {L R : Finset ℕ}
    (idx : m=2*l+1) (big : 80≤l) (span : 32*d^2≤2^l) (od : Odd d)
    (gx : 5*d<2^s) (ux : 2^s<10*d) (ed : e∣d) (one : 1<e) (lt : e<d)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*d*2^Nat.log 2 e) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) {p : ℕ} (pp : p.Prime) (dp : d=p^2) : False := by
  subst d
  by_cases largep : 100000000000000000≤p
  · exact no_adjacent_late @gaps (d:=p^2) (s:=s) idx big span gx ux ed one lt ix disc dis
      ord left right pp pp (pow_two p) largep le_rfl (by omega)
  · have cap : 10*p^2≤32*(p^2)^2 := by nlinarith only [Nat.le_mul_self (p^2)]
    have sl : s≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ux.le.trans (cap.trans span))
    have p3 : 3≤p := by
      obtain ⟨k,hk⟩:=od.of_dvd_nat (dvd_pow_self p (by decide : 2≠0))
      have two:=pp.two_le
      omega
    exact no_small_square_late g4 g8 a4 a8 (s:=s) (i:=i) pp (by omega) p3 idx big (by omega)
      gx ux ed one lt ix disc dis ord left right
end
end OMA.ResidualGaussian

/- The first possible direct seed costs at least ten binary digits in the binary source. -/
namespace OMA.ResidualGaussian
open Finset

private theorem direct_floor {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : (ordCompl[2] (1+q)).Prime)
    (shift : 32∣1+q) (res : p%3=1) (link : 1+p=2*q) : 1024≤p := by
  by_contra! small
  have obs : ∀q∈range 513, q.Prime → (ordCompl[2] (1+q)).Prime → 32∣1+q →
      (2*q-1)%3=1 → ¬(2*q-1).Prime := by decide +kernel
  exact obs q (mem_range.mpr (by omega)) qp rp shift (by rwa [show 2*q-1=p by omega]) (by rwa [show 2*q-1=p by omega])

theorem direct_card_ten {a : ℕ} (ha : 0<a) {S : Finset ℕ} (pr : ∀q∈S,q.Prime) :
    10*(S.filter (fun p=>p∣1+2^a ∧ p%3=1 ∧ ∃q∈S,ordCompl[2] (1+q)∈S ∧ 32∣1+q ∧ 1+p=2*q)).card ≤ a := by
  let D:=S.filter (fun p=>p∣1+2^a ∧ p%3=1 ∧ ∃q∈S,ordCompl[2] (1+q)∈S ∧ 32∣1+q ∧ 1+p=2*q)
  have prime (p : ℕ) (h : p∈D) := pr p (filter_subset _ _ h)
  have low (p : ℕ) (h : p∈D) : 1024≤p := by
    obtain ⟨_,_,res,q,qs,rs,div,eq⟩:=mem_filter.mp h
    exact direct_floor (prime p h) (pr q qs) (pr _ rs) div res eq
  have lb : 1024^D.card ≤ ∏p∈D,p := by
    simpa using prod_le_prod' low
  have dv : (∏p∈D,p)∣1+2^a := prod_primes_dvd (1+2^a) (fun q h=>(prime q h).prime) (fun q h=>(mem_filter.mp h).2.1)
  have lim := lb.trans (Nat.le_of_dvd (by positivity) dv)
  have two : 1<2^a := Nat.one_lt_pow (by omega) (by decide)
  have pw : 2^(10*D.card)<2^(a+1) := by
    rw [pow_mul,pow_succ]
    change 1024^D.card<2^a*2
    omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp pw)

end OMA.ResidualGaussian

namespace OMA.GaussianWideProject
open Finset
theorem shape_sound {W : List ℕ} {s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))} {r : (ℕ×List ℕ)} :
    let available (P : Finset ℕ) := P.filter (fun q=>∀r∈P,¬q∣r+1)
    let oddIndex (B : ℕ) := 2*((Nat.log 2 B-1)/2)+1
    let shapeOK (W : List ℕ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Bool :=
      let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      decide (side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
        ∀I∈(available side.2).powerset, (List.range (Nat.log 2 (B+1)+1)).all (fun j=>
          let q:=2^j*(∏x∈I,x)-1
          decide (side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2 →
            W.any (fun v=>decide (1<q.gcd v ∧ q.gcd v<q))=true))=true)
    let classified (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
        ∀I∈(available side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
          side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
    shapeOK W s r=true → classified s r := by
  intro available oddIndex shapeOK classified valid
  obtain ⟨rise,three,cap,checked⟩:=of_decide_eq_true valid
  refine ⟨rise,three,cap,?_⟩
  intro I hI j hj q lo hi off miss
  have line:=of_decide_eq_true (List.all_eq_true.mp (checked I hI) j
    (List.mem_range.mpr (Finset.mem_range.mp hj)))
  obtain ⟨v,_,hit⟩:=List.any_eq_true.mp (line lo hi off (fun h=>miss (List.mem_toFinset.mpr h)))
  have factor:=of_decide_eq_true hit
  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left q v) factor.1 factor.2

set_option maxHeartbeats 1800000 in
theorem shared_segments {pool : List ℕ} {e : ℕ} {t eps rad : ℚ} (Good : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))→Prop)
    {start stop : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))} (initial : ∃s∈start,Good s) (ending : ¬∃s∈stop,Good s)
    (W : List ℕ) (cs : List (List (ℕ×List ℕ))) :
    let mass (P : Finset ℕ) : ℚ := ∏q∈P,(1+1/(q:ℚ))
    let available (P : Finset ℕ) := P.filter (fun q=>∀r∈P,¬q∣r+1)
    let oddIndex (B : ℕ) := 2*((Nat.log 2 B-1)/2)+1
    let upperBound (P : Finset ℕ) (B : ℕ) : ℚ :=
      mass P*((((B:ℚ)+1)/((B:ℚ)-1))^(available P).card*(4*(2:ℚ)^oddIndex B/(4*(2:ℚ)^oddIndex B-3)))
    let advance (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)) :=
      if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
    let shapeOK (W : List ℕ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Bool :=
      let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      decide (side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
        ∀I∈(available side.2).powerset, (List.range (Nat.log 2 (B+1)+1)).all (fun j=>
          let q:=2^j*(∏x∈I,x)-1
          decide (side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2 →
            W.any (fun v=>decide (1<q.gcd v ∧ q.gcd v<q))=true))=true)
    let separated (t rad : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      if r.1%2=0 then (t+rad)*upperBound s.1.2 (r.1/2) < mass s.2.2
      else upperBound s.2.2 (r.1/2) < (t-rad)*mass s.1.2
    let fits (p u : ℕ) (t eps : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      if r.1%2=0 then
        ((mass s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+(upperBound s.1.2 (r.1/2)+eps)*u
      else
        (mass s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+((upperBound s.2.2 (r.1/2)+eps)/t)*u
    let covered (pool : List ℕ) (e : ℕ) (t eps : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      ∀p k : ℕ,p.Prime→3≤p→p<10^17→k≤56→2^k≤p ∧ p<2^(k+1)→
        5*p^2<2^(2*k+e) ∧ 2^(2*k+e)<10*p^2 ∧ 2^(2*k+e)≤10*p*2^k →
        p∉s.1.2→p∉s.2.2→fits p (2^k) t eps s r → p∈pool
    let endpoints (t eps : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : ℚ×ℚ :=
      if r.1%2=0 then ((mass s.2.2-eps)/t,upperBound s.1.2 (r.1/2)+eps)
      else (mass s.1.2-eps,(upperBound s.2.2 (r.1/2)+eps)/t)
    let scan (W pool : List ℕ) (P R : Finset ℕ) (e : ℕ) (lo hi : ℚ) : Bool :=
      (List.range ((if hi<lo then min 56 (Nat.log 2 ⌊(1:ℚ)/(lo-hi)⌋₊) else 56)+1)).all (fun j=>
        let u:=2^j
        let b:=max 3 (max u ⌈lo*(u:ℚ)⌉₊)
        let z:=min (10^17-1) (min (2*u-1) (1+⌊hi*(u:ℚ)⌋₊))
        let a:=2^(2*j+e)
        (List.range (z+1-b)).all (fun i=>
          let n:=b+i
          decide (5*n^2<a → a<10*n^2 → a≤10*n*u → n∉P → n∉R → n∉pool →
            W.any (fun v=>decide (1<n.gcd v ∧ n.gcd v<n))=true)))
    let narrow (W : List ℕ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Bool :=
      let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      decide (side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
        ∀I∈(available side.2).powerset, (List.range (Nat.log 2 ((B+1)/(∏x∈I,x))+1)).all (fun j=>
          let q:=2^j*(∏x∈I,x)-1
          decide (side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2 →
            W.any (fun v=>decide (1<q.gcd v ∧ q.gcd v<q))=true))=true)
    let sharedCheck (W pool : List ℕ) (e : ℕ) (t eps rad : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Bool :=
      let pts:=endpoints t eps s r
      narrow W s r && decide (separated t rad s r) && scan W pool s.1.2 s.2.2 e pts.1 pts.2
    let sharedValid (W pool : List ℕ) (e : ℕ) (t eps rad : ℚ) (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (rows : List (ℕ×List ℕ)) :=
      rows.foldr (fun r rest (todo : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)))=>
        match todo with
        | []=>false
        | s::more=>sharedCheck W pool e t eps rad s r && rest (advance s r++more)) (fun _=>true) stack
    let raw (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) :=
      match stack with
      | []=>[]
      | s::more=>advance s r++more
    let replay (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (rows : List (ℕ×List ℕ)) := rows.foldl raw stack 
    (∀W s r,shapeOK W s r=true → separated t rad s r → covered pool e t eps s r → Good s → ∃z∈advance s r,Good z) →
    cs.foldl replay start=stop →
    (∀i,i<cs.length → sharedValid W pool e t eps rad ((cs.take i).foldl replay start) cs[i]! =true) → False := by
  intro mass available oddIndex upperBound advance shapeOK separated fits covered endpoints scan narrow sharedCheck sharedValid raw replay step done ok
  have scan_excludes {W pool : List ℕ} {P R : Finset ℕ} {p k e : ℕ} {lo hi : ℚ}
      (pp : p.Prime) (p3 : 3≤p) (cap : p<10^17) (kb : k≤56)
      (dy : 2^k≤p ∧ p<2^(k+1))
      (charge : 5*p^2<2^(2*k+e) ∧ 2^(2*k+e)<10*p^2 ∧ 2^(2*k+e)≤10*p*2^k)
      (outside : p∉pool) (pP : p∉P) (pR : p∉R) (test : scan W pool P R e lo hi=true)
      (low : lo*((2^k:ℕ):ℚ)≤p) (high : (p:ℚ)≤1+hi*((2^k:ℕ):ℚ)) : False := by
    let u:=2^k
    let b:=max 3 (max u ⌈lo*(u:ℚ)⌉₊)
    let z:=min (10^17-1) (min (2*u-1) (1+⌊hi*(u:ℚ)⌋₊))
    have lb : b≤p := max_le p3 (max_le dy.1 (Nat.ceil_le.mpr low))
    have sub : ((p-1:ℕ):ℚ)=(p:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1≤p)]; norm_num
    have top : p-1≤⌊hi*(u:ℚ)⌋₊ := Nat.le_floor (by rw [sub]; linarith)
    have rise : p<2*u := by simpa [u,pow_succ,mul_comm] using dy.2
    have ub : p≤z := le_min (by omega) (le_min (by omega) (by omega))
    have within : k< (if hi<lo then min 56 (Nat.log 2 ⌊(1:ℚ)/(lo-hi)⌋₊) else 56)+1 := by
      by_cases separated : hi<lo
      · have pos : 0<lo-hi := by linarith
        have limit : (((2^k:ℕ):ℚ))≤1/(lo-hi) := (le_div_iff₀ pos).mpr (by nlinarith)
        have cut:=Nat.le_log_of_pow_le (by decide : 1<2) (Nat.le_floor limit)
        simpa only [if_pos separated,Nat.lt_succ_iff] using le_min kb cut
      · simpa only [if_neg separated,Nat.lt_succ_iff] using kb
    have scale:=List.all_eq_true.mp test k (List.mem_range.mpr within)
    have member : p-b∈List.range (z+1-b) := List.mem_range.mpr (by omega)
    have line:=of_decide_eq_true (List.all_eq_true.mp scale (p-b) member)
    have equal : b+(p-b)=p := by omega
    change (5*(b+(p-b))^2<2^(2*k+e) → 2^(2*k+e)<10*(b+(p-b))^2 →
      2^(2*k+e)≤10*(b+(p-b))*u → b+(p-b)∉P → b+(p-b)∉R → b+(p-b)∉pool →
      W.any (fun v=>decide (1<(b+(p-b)).gcd v ∧ (b+(p-b)).gcd v<b+(p-b)))=true) at line
    rw [equal] at line
    obtain ⟨v,_,hit⟩:=List.any_eq_true.mp (line charge.1 charge.2.1 charge.2.2 pP pR outside)
    have factor:=of_decide_eq_true hit
    exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left p v) factor.1 factor.2 pp
  have widen {W : List ℕ} {s r} (test : narrow W s r=true) : shapeOK W s r=true := by
    obtain ⟨rise,three,cut,classes⟩:=of_decide_eq_true test
    apply decide_eq_true
    refine ⟨rise,three,cut,?_⟩
    intro I hI
    apply List.all_eq_true.mpr
    intro j _
    apply decide_eq_true
    intro lower upper off miss
    have scale {b B base j : ℕ} (lower : b<2^j*base-1) (upper : 2^j*base-1≤B) :
        j<Nat.log 2 ((B+1)/base)+1 := by
      have positive : 0<base := by
        by_contra! zero
        have eq : base=0 := by omega
        simp [eq] at lower
      have mul : 2^j*base≤B+1 := by omega
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.le_div_iff_mul_le positive).mpr mul))
    have line:=of_decide_eq_true (List.all_eq_true.mp (classes I hI) j (List.mem_range.mpr (scale lower upper)))
    exact line lower upper off miss
  have push {s r} (test : sharedCheck W pool e t eps rad s r=true) (good : Good s) :
      ∃z∈advance s r,Good z := by
    obtain ⟨both,grid⟩:=Bool.and_eq_true_iff.mp test
    obtain ⟨shape,sep⟩:=Bool.and_eq_true_iff.mp both
    apply step W s r (widen shape) (of_decide_eq_true sep) _ good
    intro p k pp p3 cp kb dy charge pP pR hit
    by_contra out
    apply scan_excludes pp p3 cp kb dy charge out pP pR grid
    · by_cases dir : r.1%2=0 <;> simp only [fits,endpoints,dir,if_true,if_false] at hit ⊢ <;> exact hit.1
    · by_cases dir : r.1%2=0 <;> simp only [fits,endpoints,dir,if_true,if_false] at hit ⊢ <;> exact hit.2
  let viable (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) := ∃s∈stack,Good s
  have block (rows : List (ℕ×List ℕ)) (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (valid : sharedValid W pool e t eps rad stack rows=true) :
      viable stack → viable (replay stack rows) := by
    induction rows generalizing stack with
    | nil=>exact id
    | cons r rows ih=>
      cases stack with
      | nil=>simp [sharedValid] at valid
      | cons s more=>
        simp only [sharedValid,List.foldr_cons,Bool.and_eq_true] at valid
        intro ⟨z,hz,hcons⟩
        apply ih (advance s r++more) valid.2
        rcases List.mem_cons.mp hz with h|tail
        · subst z; obtain ⟨a,ha,hc⟩:=push valid.1 hcons
          exact ⟨a,List.mem_append_left _ ha,hc⟩
        · exact ⟨z,List.mem_append_right _ tail,hcons⟩
  have cover (rows : List (List (ℕ×List ℕ))) (st : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (last : rows.foldl replay st=stop)
      (tests : ∀i,i<rows.length → sharedValid W pool e t eps rad ((rows.take i).foldl replay st) rows[i]! =true) :
      viable st → viable stop := by
    induction rows generalizing st with
    | nil=>change st=stop at last; rw [last]; exact id
    | cons r rows ih=>
      have first:=tests 0 (by simp)
      simp only [List.take_zero,List.foldl_nil,List.getElem!_cons_zero] at first
      intro h
      apply ih (replay st r) last _ (block r st first h)
      intro i hi
      have next:=tests (i+1) (by simpa using hi)
      simpa only [List.take_succ_cons,List.foldl_cons,List.getElem!_cons_succ] using next
  exact ending (cover cs start done ok initial)
theorem ratio_step {L R : Finset ℕ} {C D i j : ℕ} {t rad : ℚ}
    (pos : 0<(t-rad) ∧ 0<(t+rad)) (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (low : (t-rad)*(∏q∈L,(1+1/(q:ℚ))) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (high : (∏q∈R,(1+1/(q:ℚ))) ≤ (t+rad)*(∏q∈L,(1+1/(q:ℚ))))
    {W : List ℕ} {s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))} {r : (ℕ×List ℕ)} :
    let mass (P : Finset ℕ) : ℚ := ∏q∈P,(1+1/(q:ℚ))
    let available (P : Finset ℕ) := P.filter (fun q=>∀r∈P,¬q∣r+1)
    let oddIndex (B : ℕ) := 2*((Nat.log 2 B-1)/2)+1
    let upperBound (P : Finset ℕ) (B : ℕ) : ℚ :=
      mass P*((((B:ℚ)+1)/((B:ℚ)-1))^(available P).card*(4*(2:ℚ)^oddIndex B/(4*(2:ℚ)^oddIndex B-3)))
    let advance (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)) :=
      if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
    let shapeOK (W : List ℕ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Bool :=
      let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      decide (side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
        ∀I∈(available side.2).powerset, (List.range (Nat.log 2 (B+1)+1)).all (fun j=>
          let q:=2^j*(∏x∈I,x)-1
          decide (side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2 →
            W.any (fun v=>decide (1<q.gcd v ∧ q.gcd v<q))=true))=true)
    let separated (t rad : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      if r.1%2=0 then (t+rad)*upperBound s.1.2 (r.1/2) < mass s.2.2
      else upperBound s.2.2 (r.1/2) < (t-rad)*mass s.1.2
    let consistent (L R : Finset ℕ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) := L.filter (fun q=>q ≤ s.1.1)=s.1.2 ∧ R.filter (fun q=>q ≤ s.2.1)=s.2.2
    shapeOK W s r=true → separated t rad s r → consistent L R s → ∃z∈advance s r,consistent L R z := by
  intro mass available oddIndex upperBound advance shapeOK separated consistent valid sep agree
  let lo:=t-rad
  let hi:=t+rad
  change lo*mass L ≤ mass R at low
  change mass R ≤ hi*mass L at high
  let testCandidates (W : List ℕ) (b B : ℕ) (P F : Finset ℕ) (kids : List ℕ) : Bool :=
    let test (base j : ℕ) :=
      let q:=2^j*base-1
      decide (b<q → q≤B → q∉F → q∉kids → W.any (fun v=>decide (1<q.gcd v ∧ q.gcd v<q))=true)
    decide (∀I∈(available P).powerset,
      (List.range (Nat.log 2 (B+1)+1)).all (test (∏r∈I,r))=true)

  let check (W : List ℕ) (lo hi : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Bool :=
    let B:=r.1/2
    let left:=r.1%2=0
    let side:=if left then s.1 else s.2
    let other:=if left then s.2 else s.1
    decide (side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
        (if left then hi*upperBound side.2 B < mass other.2 else upperBound side.2 B < lo*mass other.2)) &&
      testCandidates W side.1 B side.2 (insert 5 other.2) r.2

  have classify {P F : Finset ℕ} {kids W : List ℕ} {b B : ℕ}
      (cert : testCandidates W b B P F kids=true) :
      ∀I∈(available P).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
        b<q → q≤B → q∉F → q∉kids.toFinset → ¬q.Prime := by
    simp only [testCandidates,decide_eq_true_eq,List.all_eq_true,List.mem_range,List.any_eq_true] at cert
    intro I iA j jB q bq qB no nk qp
    have jj := mem_range.mp jB
    obtain ⟨v,_,w⟩:=cert I iA j jj bq qB no (fun h=>nk (List.mem_toFinset.mpr h))
    exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left q v) w.1 w.2 qp

  have one_step {Q P F : Finset ℕ} {b B C t : ℕ} {W kids : List ℕ} {low : ℚ}
      (pr : ∀q∈Q,q.Prime ∧ q≠2) (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
      (off : ∀q∈Q,q∉F) (lower : low ≤ mass Q) (pref : Q.filter (·≤b)=P)
      (rise : b≤B) (n3 : 3≤oddIndex B) (cut : 2^oddIndex B≤B) (small : upperBound P B<low)
      (cert : testCandidates W b B P F kids=true) :
      ∃q∈kids,Q.filter (·≤q)=insert q P := by
    let n:=oddIndex B
    have go:=OMA.MultiPrimePrefix.branch (d:=1) (J:=Nat.log 2 (B+1)) (R:=kids.toFinset) (B:=B)
      (b:=b) (by decide) (fun q h=>⟨(pr q h).1,(pr q h).2,(pr q h).1.not_dvd_one⟩)
      (by simpa using flat) off lower pref (A:=available P) rfl (rem:=1) (by simp)
      rise (show Odd (oddIndex B) from ⟨_,rfl⟩) n3 cut le_rfl (by simpa [upperBound,mass] using small) (by
        intro I h δ hd j hj q bq qB nf nk
        have d1 : δ=1 := Nat.eq_one_of_dvd_one (Nat.mem_divisors.mp hd).1
        subst δ
        have qq : q=2^j*(∏r∈I,r)-1 := by simp [q]
        rw [qq] at bq qB nf nk ⊢
        exact classify cert I h j hj bq qB nf nk)
    simpa using go

  have sub_mass {a : ℕ} {P Q : Finset ℕ} (pref : Q.filter (·≤a)=P) : mass P ≤ mass Q := by
    subst P
    apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset ..)
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)

  have step_sound {W : List ℕ}
      {s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))} {r : (ℕ×List ℕ)}
      (valid : check W lo hi s r=true) (m : consistent L R s) : ∃z∈advance s r,consistent L R z := by
    obtain ⟨ml,mr⟩:=m
    have cutL : s.1.2⊆L := ml ▸ filter_subset ..
    have cutR : s.2.2⊆R := mr ▸ filter_subset ..
    by_cases go : r.1%2=0
    · simp only [check,if_pos go,Bool.and_eq_true,decide_eq_true_eq] at valid
      obtain ⟨⟨rise,n3,cut,small⟩,good⟩:=valid
      have limit : mass s.2.2/hi ≤ mass L := (div_le_iff₀ pos.2).mpr (by simpa [mul_comm] using (sub_mass mr).trans high)
      have fail : upperBound s.1.2 (r.1/2) < mass s.2.2/hi := (lt_div_iff₀ pos.2).mpr (by simpa [mul_comm] using small)
      have off (q : ℕ) (h : q∈L) : q∉insert 5 s.2.2 := by
        simpa only [mem_insert,not_or] using And.intro (lp q h).2.2 (fun y=>Finset.disjoint_left.mp dis h (cutR y))
      obtain ⟨q,qm,p⟩:=one_step (fun q h=>⟨(lp q h).1,(lp q h).2.1⟩) leq off limit ml rise n3 cut fail good
      exact ⟨((q,insert q s.1.2),s.2),by simp only [advance,if_pos go]; exact List.mem_map_of_mem qm,⟨p,mr⟩⟩
    · simp only [check,if_neg go,Bool.and_eq_true,decide_eq_true_eq] at valid
      obtain ⟨⟨rise,n3,cut,small⟩,good⟩:=valid
      have limit : lo*mass s.1.2 ≤ mass R := (mul_le_mul_of_nonneg_left (sub_mass ml) pos.1.le).trans low
      have off (q : ℕ) (h : q∈R) : q∉insert 5 s.1.2 := by
        simpa only [mem_insert,not_or] using And.intro (rp q h).2.2 (fun y=>Finset.disjoint_left.mp dis (cutL y) h)
      obtain ⟨q,qm,p⟩:=one_step (fun q h=>⟨(rp q h).1,(rp q h).2.1⟩) req off limit mr rise n3 cut small good
      exact ⟨(s.1,(q,insert q s.2.2)),by simp only [advance,if_neg go]; exact List.mem_map_of_mem qm,⟨ml,p⟩⟩

  apply step_sound (W:=W) _ agree
  obtain ⟨rise,n3,cut,classes⟩:=of_decide_eq_true valid
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  by_cases dir : r.1%2=0
  · simp only [separated,if_pos dir] at sep
    exact ⟨⟨rise,n3,cut,by simp only [if_pos dir]; exact sep⟩,decide_eq_true classes⟩
  · simp only [separated,if_neg dir] at sep
    exact ⟨⟨rise,n3,cut,by simp only [if_neg dir]; exact sep⟩,decide_eq_true classes⟩
end OMA.GaussianWideProject

namespace OMA.GaussianWideProject
open Finset
section
variable (Good : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))→Prop) (step :
    let mass (P : Finset ℕ) : ℚ := ∏q∈P,(1+1/(q:ℚ))
    let available (P : Finset ℕ) := P.filter (fun q=>∀r∈P,¬q∣r+1)
    let oddIndex (B : ℕ) := 2*((Nat.log 2 B-1)/2)+1
    let upperBound (P : Finset ℕ) (B : ℕ) : ℚ :=
      mass P*((((B:ℚ)+1)/((B:ℚ)-1))^(available P).card*(4*(2:ℚ)^oddIndex B/(4*(2:ℚ)^oddIndex B-3)))
    let advance (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)) :=
      if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
    let shapeOK (W : List ℕ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Bool :=
      let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      decide (side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
        ∀I∈(available side.2).powerset, (List.range (Nat.log 2 (B+1)+1)).all (fun j=>
          let q:=2^j*(∏x∈I,x)-1
          decide (side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2 →
            W.any (fun v=>decide (1<q.gcd v ∧ q.gcd v<q))=true))=true)
    let separated (t rad : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      if r.1%2=0 then (t+rad)*upperBound s.1.2 (r.1/2) < mass s.2.2
      else upperBound s.2.2 (r.1/2) < (t-rad)*mass s.1.2
    let fits (p u : ℕ) (t eps : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      if r.1%2=0 then
        ((mass s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+(upperBound s.1.2 (r.1/2)+eps)*u
      else
        (mass s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+((upperBound s.2.2 (r.1/2)+eps)/t)*u
    let covered (pool : List ℕ) (e : ℕ) (t eps : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      ∀p k : ℕ,p.Prime→3≤p→p<10^17→k≤56→2^k≤p ∧ p<2^(k+1)→
        5*p^2<2^(2*k+e) ∧ 2^(2*k+e)<10*p^2 ∧ 2^(2*k+e)≤10*p*2^k →
        p∉s.1.2→p∉s.2.2→fits p (2^k) t eps s r → p∈pool
    ∀W s r,shapeOK W s r=true → separated (5/4:ℚ) (1/1000000000000:ℚ) s r → covered [5,17,19,37,79,149,257,293,631,1171,1181,1229,1231,1283,2341,2441,2459,2521,4703,4721,9439,9833,18731,39019,39023,75503,75511,78049,80671,149839,157327,161323,314597,314651,599359,604073,604249,624271,645367,1258597,1258601,2416399,2517197,4833397,4833991,5162221,5162923,9589693,9666779,19331153,20137547,20651681,38667113,39953299,77314697,79906597,618517573,618673793,2577607891,4948140577] 3 (5/4:ℚ) (1/100000000000000000000:ℚ) s r → Good s → ∃z∈advance s r,Good z)
include Good step
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared4p5 : ¬∃s∈([([7,127],[3,23,31,991]),([7,127],[3,23,31,1471]),([7,223],[3,23,31]),([7],[3,23,127]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967293,14675964,262140,16380,262141,1048573,16381,1540093,12013,67108332,134216700,8388541,32760,253,1048572,4294955005,4193785,4294967292,2097145,1645,32761,7933,1501,3901,1048441,3757047804,1073733612,33554365,67096573,394192381,2147466684,48098738173,524221,366973,1981,765,1521,3061,1980,3325,445,15853,733,381,3564,57324,2097144,2096893,375704785,999421,733945,524220,1048440,973,972,3900,121]
  let p : Array ℕ := #[127,131071,524287,1048573,487,28663,8191,751,16381,7337983,61,31231,770047,1951,11467,262111,16777183,4194271,67108351,3079627,33548287,191,31,13,1048447,2096893,183487,33554167,3,1471,7927,1783,47,223,3583,6007,187852393,524221,197096191,2147483647,499711,366973,991,383,103]
  let blocks : List (List (ℕ×List ℕ)) := ([
    [[41,29],[4,30,6],[4,6],[20],[20],[21],[3,31],[2,6],[2,8]],
    [[2],[42],[43,32,10,0],[22,10,0],[2,23,0,33,34,6],[13],[22,4],[6,7],[8]],
    [[23,0,4,7],[44],[6,7],[6,35],[6],[8,13],[8],[4,0,4,7,13,6,14,11],[3]],
    [[3],[3],[45,6],[2,8,5],[2,5],[2],[2],[4,14,8,11],[0,8,1,15,2,24,36]],
    [[2,5],[14,1],[14],[1,5,2],[5,15],[24],[46],[1,5,1,2],[24]],
    [[0,37,2],[0,2],[0,3,16],[1,17],[9,9],[9],[25,17,9,18],[0],[0]],
    [[26],[27,3],[15],[1,3],[1],[1,5,1],[47],[27,24,3],[16,3]],
    [[15,25],[15],[48],[1,5,1,2],[16],[16],[0,25],[0],[0]],
    [[49,11,1,26],[1,5,1,2],[5,1],[5],[28,2,12,19],[10,17,9],[29,12,3,19,16,20],[1],[9,9]],
    [[9],[25,9,27],[17,27],[30],[30],[29,20],[0],[0],[0,12,3,19,16,20,38]],
    [[10],[10],[10],[17,18],[26],[17,18],[31,39],[31],[0]],
    [[28],[0],[1,3],[1],[7,26,40,2],[11,41,2],[11,2],[11,3],[11]],
    [[18],[7,2],[7],[7],[50],[32,1],[32],[4],[4]],
    [[33,0,4,7,13,14,11,1],[12],[12],[12],[12],[51,8,1],[5,1],[5],[14,15]],
    [[52],[5,1],[7,2],[18,12],[18],[33],[34,7],[21,42],[8]],
    [[35,0,21],[36,21,43,4],[23,4],[6],[37,4],[37],[36],[53],[35,21]],
    [[34],[38,10,0],[54,0],[55,4],[3],[38],[13,23,22],[39,22,44,0],[3,28,0]],
    [[56],[3],[19,0],[3,28,22],[19],[19],[39],[13,10],[40,0]],
    [[40]]]: List (List (List ℕ))).map (fun c=>c.map (fun r=>(b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=3) (t:=5/4) (eps:=1/10^20) (rad:=1/10^12) Good live (by simp : ¬∃s∈([] : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))),Good s) [3,2,5,7,11,13,17,19,31,233,47,23,331,29,123386211637,10078976014283,10694513996131,116258997553954,153646735308785,7611880736414089,11960020615940207,1881706404034128387] blocks step
  · decide +kernel
  · intro k h
    change k<19 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared4p4 : ¬∃s∈([([7,127,3583],[3,23,31,367,8191]),([7,127,3583],[3,23,31,367,11743]),([7,127,3583],[3,23,31,367,63487]),([7,127,8191],[3,23,31,367]),([7,127,28447],[3,23,31,367]),([7,127],[3,23,31,991]),([7,127],[3,23,31,1471]),([7,223],[3,23,31]),([7],[3,23,127]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967292,66584064,8388540,2097144,67096572,33554364,67108332,4294967293,192390205,520093693,1048572,1073733612,134216700,2097145,7280652,3641340,29130732,16252861,2147466684,33554365,4294955004,113784,939351804,117403644,1048573,8388541,1015801,133144764,65011453,130022893,4160732605,130007425,262141,507901,14675964,262140,7338684,4398012891132,4193784,1048440,32505721,65011585,4193785,465961980,1835004,134216701,29129724,67108333,123570424766464,140736412254204,58250832,524220,2096892]
  let p : Array ℕ := #[524287,1048573,4194271,131071,16777183,253951,67108351,63487,11743,33554167,33548287,1048447,262111,733,991,3967,28663,2096893,507901,8191,3640327,58261471,16381,524221,8126431,7337983,56893,917503,1820671,1834993,16252861,32505727,96195103,28447,455167,14680063,2147483647,65011447,58701823,3669343,14565367,260046847,536866807,66572383,29125417]
  let table : Array (List ℕ) := #[[3],[6],[1,2],[11],[13],[4],[2],[15],[16],[12],[2,1],[7],[5,1],[18],[0,6],[10],[0,9],[0],[21],[9,13,14,15,8,7,5],[5],[8],[9],[20],[26],[1],[2,0],[1,0,2],[5,1,2],[31,17],[23],[32],[25,0],[14,1],[14],[24,5],[0,21,6],[22],[39],[10,16,3],[23,3,0],[8,8,22,7,5,12,0,11],[17,12,18,0,11],[28,18,23,24],[29,30],[8,0,11],[7,17],[8,11,1,24,4,31],[29,30,4],[8,4],[7,32],[8,37],[30,32],[30],[8,31],[17,17],[28,24],[40],[9,23,0],[9,0],[41,1,4],[19,11,1],[19,1,17],[19],[42],[8,8,22,7,3,5,12,11],[20,38],[9,7,3,5,0],[10,19,16,3],[24,3],[14,0],[14,19,16,0],[33],[14,19,16,3,0],[17,18,0],[7,0],[7,1,4],[1,20,2,25],[12,2],[6,25],[17,1],[17],[34,1,20],[43,20,25],[34,19,16,3,20],[19,1],[35,22,33],[44,33,3,34,0],[33,13,14,15,8,7,3],[35,26],[10,3],[7,3,0],[45,0,2],[46,26],[47],[25,18,0],[36,34,0,27,28,29],[4,0,2],[4,2],[0,10,9],[5,27,1,28,29,39,2,35],[36,28,29],[12,2,40,4,10,21],[0,4,10,6],[0,10,6],[7,13,14,15,8,7,5,41],[37,42,36],[48,36],[49],[37],[0,10,21,6],[27,4,10],[0,10,43],[1,2,4],[22,4,9],[22,9],[50,35,4],[4,4],[27,10,9],[27],[4,44],[1,4],[4,0],[15,27,1],[51,26,3],[10,3,12],[52,12,0],[2,23,0],[2,11,1],[38,1],[38],[10,12]]
  let blocks : List (List (ℕ×List ℕ)) := ([3875400107088051735,93715834024479111,4258696598481182900,4549871242705455359,5084148475392335630,93884348331124220,6035877983148981418,1127057243668595712,2997799356761419349,3058569347296410028,7243461946795672390,7521722051419024564,7837301166513920590,1671734574476116810,434342988868606577,13783914936494111,1543884499299377664,45443521,650117902084502818,742991891620770893,835865903438536088,286867788336850653,278680146431102331,1645689200438191692,10709419600521361253,2388759544031993997,1191957759747935798,560147641122745505,3594148447047581026,18]:List ℕ).map (fun v=>(List.range (if v=18 then 1 else 9)).map (fun j=>let i:=v/132^j%132; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=3) (t:=5/4) (eps:=1/10^20) (rad:=1/10^12) Good live (shared4p5 Good step) [3,2,5,7,17,19,11,13,47,31,61,233,113,71,2208968153215070151458,222538630438909391713093,5775683276830561231833357,9241659740223691789125293,20316316043211116320337767,1806390855675902156171016331,9362000056429356772598376635,124332189038989219431817109239] blocks step
  · decide +kernel
  · intro k h
    change k<30 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared4p3 : ¬∃s∈([([7,31,127,991,7927],[3,11,43]),([7,31,127,991,8191],[3,11,43]),([7,31,127,991,13873],[3,11,43]),([7,31,127,1777],[3,11,43]),([7,31,127,3583],[3,11,43]),([7,31,127,3967],[3,11,43]),([7,31,223],[3,11,43]),([7,31,433],[3,11,43]),([7,31],[3,11,127]),([7,127],[3,11]),([7],[3,23]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[262140,4294967292,67108332,8388540,117403644,1048572,1039925245,33554364,32497645,134216700,2147466684,1048573,192390205,126973,4294967293,32497405,66584064,32760,3564,16380,2097144,1065221640,221952,113784,126924,733,8388541,2097145,262141,67096572,4062205,2096892,4193784,57324,3552,7933,15853,1490640961,2981659201,769653313,524220,1048440,126972,253884,15744,15864,6924,16381,7164,253,5701,253885,126925,134216701,67108333,33554365,4294955004]
  let p : Array ℕ := #[524287,1048573,4194271,131071,8191,2031103,11743,16381,16777183,58701823,28447,7933,991,33554167,1048447,126943,524221,2096893,28663,3967,223,127,733,262111,16248823,33292033,56893,61,63463,8123383,63487,13873,31,13,367,1471,1777,3583,1015423,5822821,3640327,7337983,1073733343]
  let blocks : List (List (ℕ×List ℕ)) := ([
    [[22,4,10],[22,7,10],[22,10],[5,26,3],[5,3],[5],[5],[0,26],[0]],
    [[23],[0,31,7,10],[0,7],[0],[0,10],[23],[23],[0],[42,19,4]],
    [[43,11,4],[24,4],[24,7],[24],[17],[17],[44,19],[33,11,4],[33,4]],
    [[17],[17],[45],[18,12],[18],[46],[47],[34,20],[18]],
    [[25,32,21],[48,33,21,20],[49,27],[25,21],[25],[50,27,34,12,35],[34,20],[18],[0,20,36,37,4,10]],
    [[35,22,12],[35,12],[36],[36],[13,22,12,19,4,6],[19],[19],[51,11,4,6],[1,4,3,0]],
    [[52,6],[11,28,3],[14,3,0],[26,0],[26,1],[53,2],[54],[27],[11]],
    [[9,0,2],[14,4,6,28,38,39],[20],[20],[20],[9,1,2,8],[37,29],[14],[1,8,13]],
    [[1,13],[37,29],[10],[10],[9],[14],[2],[20],[1,3,0]],
    [[12,6,7,15,23,0,14,5],[5],[5],[3,0],[3,1],[3],[9,0,2],[6,16,5],[7,1,2]],
    [[9,2],[6,5],[2],[7],[38,24],[14],[2],[55,14,1,5],[9,2]],
    [[39,1,5,17,8],[2],[2],[2],[6],[9,2],[12,5],[2],[12,24,8]],
    [[12,8],[12],[12],[6,5,17],[8,17],[8],[6],[8],[7,1]],
    [[56],[11,15,3],[11,3],[26,0],[27],[11],[13,6,7],[13,7],[28,30]],
    [[28],[13],[13],[28,22,12,19,4,6,30],[19],[19],[0,4,18],[40,7,18,3],[11,11,6,15,3]],
    [[0,18],[0],[5,18,3],[5,3],[5],[5],[15,3,0],[15,0,2],[29,18,40,41]],
    [[27],[29],[29],[15],[15,1],[15],[30,0],[30,1],[30]],
    [[31,3,23,0],[16,23,0,14,2],[6,11,6,15,0,5],[41],[41],[3,16,0],[3,0],[7,1,2],[16,2]],
    [[2],[7],[3,1],[3],[39,1,5,8],[16,16,2],[6,5],[8],[2]],
    [[16,16,2],[8],[1,13,9],[10,9],[10],[1],[6],[8],[6,11,6,15,5]],
    [[31],[31],[3,14,1],[32,1],[3,17],[3],[3],[4,14,1,2,8,25],[8]],
    [[8],[1,8,13,9],[1,13,9],[1,9,42],[38,24],[10],[1],[1],[10,9]],
    [[10],[1],[4,25],[4],[4],[16,17,2],[4,2,25],[21,13,9],[21,9]],
    [[21],[21],[4],[2],[2],[4,16,0],[4,0],[7,1],[4]],
    [[7,1],[4],[7,14,1],[32,1],[32],[4],[40],[0]]]: List (List (List ℕ))).map (fun c=>c.map (fun r=>(b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=3) (t:=5/4) (eps:=1/10^20) (rad:=1/10^12) Good live (shared4p4 Good step) [3,2,5,7,11,23,17,79,47,13,31,19,71,59,17619508339,32241893383,151903574455,230814926233,238289684074,4782353074489,5631073450783,19142665518981] blocks step
  · decide +kernel
  · intro k h
    change k<25 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared4p2 : ¬∃s∈([([7,31,127],[3,11,43]),([7,31,223],[3,11,43]),([7,31,433],[3,11,43]),([7,31],[3,11,127]),([7,127],[3,11]),([7],[3,23]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967292,4294967293,129892284,14675964,7280652,4294955005,184683593725,4256310427644,1048572,4026912,1048573,262140,2147466684,262141,66504360972,272697131004,33554364,67096572,4059132,67108332,257722620,66584064,1073733612,2097144,524220,33554365,134216700,8726295691260,136202002827324,17592135712765,3757047804,4294410240,465961980,4260868284,11005,2096892,274875744252,32992657404,30052670472,1065221640,4294955004,15744,56892,8388540,524221,1048441,1048440,8522825724,34087092540,272401862549504,17045516832,738732921853,1125899906842625,14892929943612,70368188366844]
  let p : Array ℕ := #[3640327,131071,7337983,2147483647,5503,524287,1048573,64946143,8191,16777183,2029567,4261412863,4194271,28663,2096893,33292033,67108351,33554167,262111,232980991,7927,2013457,1878523903,234786823,16381,1048447,2147477503,17043546271,92341796863,8522758417,1777,3583,524221,33252180487,137437872127,223,433,991,3967,13873,532610821,901891261,1073733343,2128155213823]
  let table : Array (List ℕ) := #[[0],[2],[5],[7],[12],[3],[11],[6],[1],[16],[3,0],[8],[9],[22],[14],[0,17],[23],[10],[25,6],[17],[0,9],[1,6,9],[0,7],[6,3],[19,2],[1,4,1],[18],[34],[13],[13,4],[9,6],[24],[1,4,8,1],[20],[29,26,28],[28],[27],[26,12],[21],[19],[15,11,29],[4,10],[4],[2,0,2],[33],[3,14,0],[40],[41,35,36,37,30,31,38],[42,30,31,20,8,39],[13,4,8],[8,20,8,1],[13,8],[8,1],[43,5],[44,24,1],[8,20,1],[10,18],[45],[11,20,8,13],[4,8,13,1,5,21],[24,24,13,1],[17,13,1,5,21,0,2],[10,1],[1,5],[1,1],[4,21],[17,2],[8,1,18],[35,18,5],[9,32,5],[9,5],[35],[46],[10,4,8,1],[1,4,8,5],[20,6,21,0,2,9],[20,9],[18,24,13,1,18,5,25],[11,13],[10,4,1],[1,4,5],[21,18,25,10,0,12,2],[21,10,14,0,12,2],[2,14,0,12,2,15],[0,15,7,16],[0,16],[26,0,12,2,15],[47,2,17,19,40,41,22,3],[6,26,3],[48,22,3],[14,3,27],[27,27,33,34],[28,33,34],[49],[29],[14,27],[36,3],[36],[37,3,11],[37,11],[38,11],[38],[39,15,16],[39],[30],[2,0,12,2,15],[2,12],[31,12,7,16],[30,2,17,7,19,23],[12,7,19,23],[50,19,23,42,22,3,11],[15,22,3,11],[15,3,11],[51,3,28],[52],[15,11],[53,43],[54],[15,3,11,29],[30,19,23],[31,15,7,16],[31,16],[4,32,5,10],[32,5,10,0,2],[18,6],[1,4,1,5],[33,7],[16,6,10,0,2],[2,0,2,9],[0,9,7],[32,7],[32],[4,25,6,10],[4,6,10,14],[3,10,14,0]]
  let blocks : List (List (ℕ×List ℕ)) := ([5889980166458255642,6334302055300148896,2037422938380515923,2111801779596598517,8001450388545289897,1994891956158592111,555900516253812827,3262354413290324330,2052218350683638538,2495787094469240912,291761752075843275,10224726844033639307,1574175776161322239,11043934000321084835,2651138260451891246,11837186062997807355,12032513357603611013,12473019729904170665,364375197019781643,444583307078846958,13349347116867984494,453699844279353868,4778510411357046308,14047112265325591985,2532604469446024135,1103361452749409625,111149249640303871,1001143378133202070,277781277866]:List ℕ).map (fun v=>(List.range (if v=277781277866 then 6 else 9)).map (fun j=>let i:=v/135^j%135; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=3) (t:=5/4) (eps:=1/10^20) (rad:=1/10^12) Good live (shared4p3 Good step) [3,2,5,7,11,13,31,17,19,47,233,29,41,181,514230714982068349310482,137424114254529408732249921,404868038936090814489799205833,962743129899067861240077165347,1210383056679741773794333201951,14476026870024755398871189496259,15830866406253382598173291894985,324946421480502298585994149031711] blocks step
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared4p1 : ¬∃s∈([([7,31,61,1951],[3,11,43,127]),([7,31,61,3583],[3,11,43,127]),([7,31,61,8191],[3,11,43,127]),([7,31,127],[3,11,43]),([7,31,223],[3,11,43]),([7,31,433],[3,11,43]),([7,31],[3,11,127]),([7,127],[3,11]),([7],[3,23]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[117403644,4294967292,2147466684,67108332,262140,2862616573,33554364,8388541,7991292,255720444,4294967293,70368188366844,1073733612,67096572,5591041,499452,8388540,2096892,89456701,178913341,57324,524220,1048573,15027666684,4294955004,4193784,2097144,44736445,262141,2795521,4294955005,33554365,11182081,127852284,16365092604,1048572,32760]
  let p : Array ℕ := #[4194271,524287,1048573,58701823,63926143,33554167,1397761,16777183,131071,2795521,28663,524221,67108351,16381,499423,1048447,8191,15607,2096893,249727,5591041,44728351,8182546303,5503,262111,2147483647,7513833343,33548287,699007,3583,1073733343,127860223]
  let table : Array (List ℕ) := #[[0],[3],[2],[1],[0,0],[12],[4],[14],[5,6],[0,5],[6,2],[18,9],[19,20],[2,3,4],[2,4],[1,4],[10],[10,9,21],[11],[1,12],[0,1],[9],[5,1,6],[5,2,6,7],[0,11,0],[1,5,3,4],[5],[11,22],[0,18,0],[2,3],[3,7],[6],[8,19,1],[16,1],[9,3],[13],[8,2],[8],[26],[15],[4,10],[7],[4,29,16,17],[15,16,17,10,8],[28,23],[4,17,13,10],[21,13,10,8],[22,8],[29,1],[7,2,6],[7,6],[17,8,24,14,1],[16,24,14,1,15],[0,14,11,0],[30],[31,9],[32],[0,14,11,1,0],[0,1,15,0],[0,15,2,0,7],[1,7,5,3,4],[33],[23,30,25],[34,25,26],[11,26,22],[23],[1,0,3,4,12],[1,4,12],[6,15,2,0],[0,2,18,0,7],[24,5,3],[24],[0,0,7],[1,3,12],[16,18],[0,14,11,1],[0,11,1],[17,1],[6,15,2],[25,2],[25],[17],[21],[15,10,8],[8,8,19,1],[13,2,0,7],[13,0],[9,27,5,3],[9,5,3],[2,31],[13,7],[0,27,5],[13,1],[22,23,16,8],[7,1,28],[7,28,2],[7,2],[27,0],[27],[35,8,19],[6,2,0],[4,17,13],[4,13],[20,16],[20,13],[20],[36]]
  let blocks : List (List (ℕ×List ℕ)) := ([867034119492203518,141344033028649751,227463472520256125,72459806066514762,121482638685515104,276854063203963056,250367030281370745,1119752198120469206,36631369646471739,20814021967989460,17992523334894415,509520707522633884,516848563579651115,13928000434414,355953744604852686,1605924353358020,1456728573368253672,1534778652845026730,1583034866195515,676247257667620450,1664854814722368244,84835247903813199,1768827360461704515,160563855140504]:List ℕ).map (fun v=>(List.range (if v=160563855140504 then 7 else 9)).map (fun j=>let i:=v/107^j%107; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=3) (t:=5/4) (eps:=1/10^20) (rad:=1/10^12) Good live (shared4p2 Good step) [3,2,5,7,11,31,47,13,17,19,233,61,59,53,67,690378195388091,1258646214832897,71303983972553954,87876039813704441,504643572083499595,11858145583694630943,39095198401404593401,2229074194991726755657] blocks step
  · decide +kernel
  · intro k h
    change k<24 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared4p0 : ¬∃s∈([((2,∅),(2,∅))]:List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))),Good s := by
  intro live
  let b : Array ℕ := #[262141,11005,8388540,67108332,218103804,1048573,1048572,3489634044,262140,524221,16381,27262764,4294967293,33554364,8388541,134216700,2795521,3324,32761,171685,2097145,1981,31165,1048441,16380,998845,686845,87229693,348918781,174459385,1073733612,349026301,999421,2096893,61,252,93,444,253,1644,7933,3901,85885,3489654060,4294967292,4193784,2097144,687085,1980,62460]
  let p : Array ℕ := #[16381,131071,8191,127,524287,4194271,1048573,103,1663,262111,13631383,31,487,343423,681481,2725927,43,61,1951,5503,31231,524221,16777183,720763,7,991,15583,7927,15493,15607,851863,1048447,43614847,33554167,67108351,109051903,2096893,42943,223,3,11,23,13,3967,2683,5451847,1983103,33548287,343543,433,853,3583,6823]
  let table : Array (List ℕ) := #[[0],[3],[0,0],[1],[7],[10],[12],[13],[4],[2],[18],[0,2],[20],[0,26,0],[5],[9,0,1],[6],[23],[5,1],[8,7,8,2],[27,13,14,15],[11,6,5],[15,5,10],[29],[11,5],[9],[14],[1,3],[34,39,24],[35,24,11],[36,40,41,11],[37,42,11,3],[38,11,16],[21,16,17,3],[1,17,3,25,43],[17,7,3],[39,3],[1,12,18],[22,19,2],[22,2],[17],[17,7],[40,25],[0,19,27,2],[0,27,2],[5,2,1],[8,7,3,8],[6,7,3,8,1],[5,9],[41,3,12],[42,12,18,44,2,28,20],[24,7,8],[24],[19,2,29],[19,29,0],[25,1],[25],[19],[8,0],[8],[6,0,1,9],[26,1],[26],[2,9,4,30,31],[2,21,4],[15,4,5,10],[12,45],[28,13,4,14,15,32],[15,6,5,10,22],[28,13,14,15,32],[4,22,33],[4,33],[7,22],[43,34,35],[30,35],[30],[44],[2,30,31,6],[2,6],[2,6,36],[11,36,5],[45],[4,21,4],[4,4],[13,6],[46],[0,28,0,20,37],[6,7,8,1],[2,4],[4,5,10,34],[31,23,46,47],[31],[32,20,37,1],[14,4,23],[14,23,6],[47,1],[5,48],[14,4],[32],[9,1],[21],[10,16,3],[48,17,3,38,49],[49,38,12,50,18,51,2],[0,19,2],[5,0,1,9],[6,52,1],[33,9,4],[16,21,4],[16,4],[16,6],[16],[33]]
  let blocks : List (List (ℕ×List ℕ)) := ([965345428253713760,56227271328065968,1179838674865486376,11088734620356149,376421246284350638,517349302774365383,1542017343870515908,1662711210479910919,187045036195574416,611679525552427420,160450181251997206,1919507626183952783,2102452080741046145,2198999247428728824,181420312584896,213806053952580041,697338994905491737,53888801848410,2744763773958510100,2848301425297062567,507979921431717]:List ℕ).map (fun v=>(List.range 9).map (fun j=>let i:=v/113^j%113; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=3) (t:=5/4) (eps:=1/10^20) (rad:=1/10^12) Good live (shared4p1 Good step) [3,2,5,7,13,11,17,31,47,23,19,181,83,29,29581398583,93974181545,163013643753,177757452461,512475844319,10475628534554,996361184515319,5469920650204517] blocks step
  · decide +kernel
  · intro k h
    change k<21 at h
    interval_cases k <;> decide +kernel
theorem universal4 : ¬Good ((2,∅),(2,∅)) := by
  intro h
  exact shared4p0 Good step ⟨_,by decide,h⟩
end

set_option maxHeartbeats 3000000 in
theorem grid4 {p k : ℕ} (pp : p.Prime) (p3 : 3≤p) (cap : p<10^17) (kb : k≤56)
    (dy : 2^k≤p ∧ p<2^(k+1))
    (charge : 5*p^2<2^(2*k+3) ∧ 2^(2*k+3)<10*p^2 ∧ 2^(2*k+3)≤10*p*2^k)
    (outside : p∉([5,17,19,37,79,149,257,293,631,1171,1181,1229,1231,1283,2341,2441,2459,2521,4703,4721,9439,9833,18731,39019,39023,75503,75511,78049,80671,149839,157327,161323,314597,314651,599359,604073,604249,624271,645367,1258597,1258601,2416399,2517197,4833397,4833991,5162221,5162923,9589693,9666779,19331153,20137547,20651681,38667113,39953299,77314697,79906597,618517573,618673793,2577607891,4948140577] : List ℕ)) (Good : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))→Prop)
    (off : ∀s,Good s→p∉s.1.2 ∧ p∉s.2.2)
    (step :
      let mass (P : Finset ℕ) : ℚ := ∏q∈P,(1+1/(q:ℚ))
      let available (P : Finset ℕ) := P.filter (fun q=>∀r∈P,¬q∣r+1)
      let oddIndex (B : ℕ) := 2*((Nat.log 2 B-1)/2)+1
      let upperBound (P : Finset ℕ) (B : ℕ) : ℚ :=
        mass P*((((B:ℚ)+1)/((B:ℚ)-1))^(available P).card*(4*(2:ℚ)^oddIndex B/(4*(2:ℚ)^oddIndex B-3)))
      let advance (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)) :=
        if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
        else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
      let classified (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
        let B:=r.1/2
        let left:=r.1%2=0
        let side:=if left then s.1 else s.2
        let other:=if left then s.2 else s.1
        side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
          ∀I∈(available side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
            side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
      let fits (p u : ℕ) (t eps : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
        if r.1%2=0 then
          ((mass s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+(upperBound s.1.2 (r.1/2)+eps)*u
        else
          (mass s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+((upperBound s.2.2 (r.1/2)+eps)/t)*u
      ∀s r,classified s r→Good s→fits p (2^k) (5/4:ℚ) (1/100000000000000000000:ℚ) s r ∨ ∃z∈advance s r,Good z) :
    ¬Good ((2,∅),(2,∅)) := by
  apply universal4 Good
  intro mass available oddIndex upperBound advance shapeOK separated fits covered W s r sh _ cover good
  rcases step s r (shape_sound (W:=W) (s:=s) (r:=r) sh) good with hit|next
  · exact (outside (cover p k pp p3 cap kb dy charge (off s good).1 (off s good).2 hit)).elim
  · exact next

set_option maxHeartbeats 3000000 in
theorem ratio4 {L R : Finset ℕ} {C D i j : ℕ} (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (low : ((5/4:ℚ)-(1/1000000000000:ℚ))*(∏q∈L,(1+1/(q:ℚ)))≤∏q∈R,(1+1/(q:ℚ))) (high : (∏q∈R,(1+1/(q:ℚ)))≤((5/4:ℚ)+(1/1000000000000:ℚ))*(∏q∈L,(1+1/(q:ℚ)))) : False := by
  have empty (S : Finset ℕ) (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠5) : S.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    obtain ⟨mem,lt⟩:=mem_filter.mp h
    have t:=(pr q mem).1.two_le
    have n:=(pr q mem).2.1
    omega
  apply universal4 (fun s=>L.filter (fun q=>q ≤ s.1.1)=s.1.2 ∧ R.filter (fun q=>q ≤ s.2.1)=s.2.2) _ ⟨empty L lp,empty R rp⟩
  intro mass available oddIndex upperBound advance shapeOK separated fits covered W s r sh sep _ good
  exact ratio_step (W:=W) (s:=s) (r:=r) (t:=5/4) (rad:=1/10^12) (by norm_num) dis lp rp leq req low high sh sep good
section
variable (Good : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))→Prop) (step :
    let mass (P : Finset ℕ) : ℚ := ∏q∈P,(1+1/(q:ℚ))
    let available (P : Finset ℕ) := P.filter (fun q=>∀r∈P,¬q∣r+1)
    let oddIndex (B : ℕ) := 2*((Nat.log 2 B-1)/2)+1
    let upperBound (P : Finset ℕ) (B : ℕ) : ℚ :=
      mass P*((((B:ℚ)+1)/((B:ℚ)-1))^(available P).card*(4*(2:ℚ)^oddIndex B/(4*(2:ℚ)^oddIndex B-3)))
    let advance (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)) :=
      if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
    let shapeOK (W : List ℕ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Bool :=
      let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      decide (side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
        ∀I∈(available side.2).powerset, (List.range (Nat.log 2 (B+1)+1)).all (fun j=>
          let q:=2^j*(∏x∈I,x)-1
          decide (side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2 →
            W.any (fun v=>decide (1<q.gcd v ∧ q.gcd v<q))=true))=true)
    let separated (t rad : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      if r.1%2=0 then (t+rad)*upperBound s.1.2 (r.1/2) < mass s.2.2
      else upperBound s.2.2 (r.1/2) < (t-rad)*mass s.1.2
    let fits (p u : ℕ) (t eps : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      if r.1%2=0 then
        ((mass s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+(upperBound s.1.2 (r.1/2)+eps)*u
      else
        (mass s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+((upperBound s.2.2 (r.1/2)+eps)/t)*u
    let covered (pool : List ℕ) (e : ℕ) (t eps : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
      ∀p k : ℕ,p.Prime→3≤p→p<10^17→k≤56→2^k≤p ∧ p<2^(k+1)→
        5*p^2<2^(2*k+e) ∧ 2^(2*k+e)<10*p^2 ∧ 2^(2*k+e)≤10*p*2^k →
        p∉s.1.2→p∉s.2.2→fits p (2^k) t eps s r → p∈pool
    ∀W s r,shapeOK W s r=true → separated (5/8:ℚ) (1/1000000000000000:ℚ) s r → covered [7,13,53,103,107,109,431,827,853,1721,1723,1733,3413,3467,6607,6823,6949,13109,13219,13759,27277,27283,54547,55009,55147,55469,109141,109147,109159,209717,209719,209743,211369,218227,220057,419483,443609,838969,845623,872747,872749,873083,873121,1677727,1677941,1690933,1691141,1691243,1745479,1745489,1745501,1760233,1760309,1760449,1774433,3355453,3355853,3355873,3382277,3382297,3382517,3490957,3491651,3492287,3492487,3520483,3520607,3520901,3548851,3548863,3549101,6710887,6711713,6712129,6764981,6765019,6981967,6982009,6985009,7040933,7041817,13421917,13423451,13424231,13527457,13963853,13963909,14081861,14083621,14195417,26843623,26848513,27054913,27927919,27927983,28163777,28180183,53694107,53697079,54116663,55855531,55855951,55866413,56327441,107387701,107393851,108240527,111711059,112655329,112668649,112668859,112720967,112721149,223506343,225309803,225337267,225442303,429551623,429576233,446927293,450620491,450674591,859150801,901240981,901242631,1731834941,1731844799,1787709169,1802478311,1802698361,3436403357,3463690423,3575418337,3604956629,6872825969,7149577403,13745612603,13746412397,13746412807,28610672347,57196619267,115372695029] 4 (5/8:ℚ) (1/100000000000000000000:ℚ) s r → Good s → ∃z∈advance s r,Good z)
include Good step
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p22 : ¬∃s∈([([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,97927],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,131071],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,228223],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,391711],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,524287],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,24481],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,62983],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,97927],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,131071],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,16381],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,12241],[]),([3,7,31,127,223,383,1531,1783,3061,6121,8191],[]),([3,7,31,127,223,383,1531,1783,3061,6121,12241],[]),([3,7,31,127,223,383,1531,1783,3061,7873],[]),([3,7,31,127,223,383,1531,1783,3061,8191],[]),([3,7,31,127,223,383,1531,1783,3967],[]),([3,7,31,127,223,383,1531,1783,7873],[]),([3,7,31,127,223,383,1531,1783,8191],[]),([3,7,31,127,223,383,1531,3061],[]),([3,7,31,127,223,383,1531,3967],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[8388540,32760,4294955004,126924,32247804,100277244,456444,97980,1430354661372,126972,1980,125964,4294967293,274875744252,3133692,2097144,2096892,262140,253884,7932,6120,6924,134216700,12534732,1566840,1048572,1048440,195852,48960,15852,16380,972,58425084,67096572,17592186044417,70368744177665,698415360,1073733612,4193784,25068540,524220,24480,5940,12180,3552,3044,3564,1500,660,252,3083917080,410735607804,34522224549889,15744,196092,15864,10700,12284,7164,1484,3060,324,2604,444,380,5340,84,3900,11004,120,24]
  let p : Array ℕ := #[524287,1048573,8191,16381,2147483647,131071,228223,24481,12241,1783,33554167,50138623,262111,127,33548287,2147477503,783421,7933,4194271,16123903,112300471,349207681,1541958541,1073733343,67108351,391711,524221,63487,991,433,1531,1777,29212543,1566847,62983,3967,6121,7873,223,31,61,6267367,1048447,97927,1523,761,383,163,167,43,487]
  let blocks : List (List (ℕ×List ℕ)) := ([
    [[4,5,6,0],[0,6,0],[12,0],[32,18,19],[33,19,32],[5,32,14,10],[5,14,10],[5,10],[5]],
    [[5],[5,10],[5],[5],[33],[32],[4,1,18],[5,18,19,14],[50,19,14,10,11,20,21]],
    [[12],[2,10,11,20,21,22],[12],[12],[34,4],[13,15],[35],[13,15,4],[13,4]],
    [[13],[13],[2],[2,11,20,21,23,22],[12],[34,4],[51,23,15],[52],[35]],
    [[8,23,15,4],[8,15,4],[8,4],[8],[8],[8,4],[8],[8],[2,22]],
    [[2],[2],[2,20],[2],[2],[2],[22,14,11],[36,11,24],[2,24]],
    [[37],[36],[2,24],[37],[22,11],[22],[4],[4,0],[4,1]],
    [[4],[4,1],[4],[14,6,25,0],[14,25,0],[0,0,16],[0,16,1],[0,1],[23,18]],
    [[4,41],[4],[0],[0],[0,1,33],[0,33],[0],[0],[0,0,16]],
    [[0,16,1],[0,1],[0],[0],[0],[14,1],[14],[14,25,0],[24,0]],
    [[15,16],[23,1],[23],[15],[24,0],[24],[15],[6,34,5],[25,5,6,12]],
    [[16,6,12,0],[16,12,0],[0,26,0],[0,0],[0,1],[0],[0,1],[0],[0,42,1]],
    [[38,1],[38],[0],[0,26,0],[0,0],[0,1],[0],[0,1],[0]],
    [[16],[16,12,0],[39,26,0],[39,0],[15],[15],[16],[26],[25,6,12]],
    [[25,12],[26],[26],[6,43,5],[6,5],[40,6],[40],[6],[6,5]],
    [[6],[6],[17,34],[17],[11,7],[11],[9,8,3],[9,3,7],[27,7,27]],
    [[17,27],[6,5],[6],[27],[17,27],[17],[9],[9,7],[9]],
    [[11,2],[11,3],[11],[9,3],[9],[7,17,2],[7,2],[7,3],[7]],
    [[7,3],[7],[7,2],[1],[1],[9,35,36,37,2],[18,36,17,2],[18,17,2,8],[3,2,8]],
    [[3,8,3],[3,3,7],[3,7],[3],[3],[3],[28],[18,8,3],[28,3]],
    [[27,7],[18],[18],[28],[3,2],[3,3],[3],[1],[41,37,2]],
    [[41,2],[1,8],[1],[1,8],[1],[11,2],[1],[1],[7,17,2]],
    [[7,2],[1],[1],[53,35],[54,17,2],[3,2],[1],[1],[55]],
    [[42,9],[42],[19,28,9],[29,9],[29],[19],[56,44,9],[43,9],[43]],
    [[57],[30,9],[30],[19,9],[19],[19],[44,29,28,30],[21,30],[20]],
    [[58,30,31],[20,31],[20],[29],[20,31],[20],[45,45],[21],[44]],
    [[10],[45],[10],[10,38,29],[46,28],[46],[21],[59,46],[10]],
    [[10,29],[60],[21],[61,13],[30,47],[62],[63,13],[47,38],[47]],
    [[48,13],[48],[64,48],[65],[66,39],[49,49,40],[10,40,13],[31,13],[67,50]],
    [[68],[10],[31,13],[31],[49,39],[69],[70]]]: List (List (List ℕ))).map (fun c=>c.map (fun r=>(b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (by simp : ¬∃s∈([] : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))),Good s) [3,2,5,7,11,13,29,17,59,397,23,31,233,53,9260011652299,47335916847569,627735194570387,1222904968895229,3950606312424827,11880838062994045,81052896753915307,109421717728754726] blocks step
  · decide +kernel
  · intro k h
    change k<30 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p21 : ¬∃s∈([([3,7,31,127,223,383,1531,1783,3061,3967,7933,8191],[]),([3,7,31,127,223,383,1531,1783,3061,3967,8191],[]),([3,7,31,127,223,383,1531,1783,3061,6121],[]),([3,7,31,127,223,383,1531,1783,3061,7873],[]),([3,7,31,127,223,383,1531,1783,3061,8191],[]),([3,7,31,127,223,383,1531,1783,3967],[]),([3,7,31,127,223,383,1531,1783,7873],[]),([3,7,31,127,223,383,1531,1783,8191],[]),([3,7,31,127,223,383,1531,3061],[]),([3,7,31,127,223,383,1531,3967],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967292,4294967293,58425084,67096572,25677333180,4294955004,8388540,33554364,51354911244,16246764,1796779020,4294955005,274825478460,478617408000,926972414472,2079207564,456444,33554365,12534732,57968892,14839971840,1073733612,1604448252,134216701,17045521404,66026865132,8253358140,50915634876204,3623052,253884,125964,1048573,100277244,134216700,2030844,67108333,133144764,2097145,137437904892,105174356713472,795701709564,2097144,524220,1048572,1048440,126972,3133692,8388541,18449261199361,37507634905089,2147466685]
  let p : Array ℕ := #[1048573,524287,2147483647,33548287,131071,4194271,67108351,1811527,228223,536866807,16777183,1015423,128958847,1566847,29212543,4261412863,4294148101,7419985921,2147477503,783421,16381,33292033,66572383,257917441,391711,50138623,100278271,12241,97927,33554167,63463,8123383,4126679071,8191,24481,62983,6267367,8522760703,12838666591,1039603783,262111,7873,802224127]
  let table : Array (List ℕ) := #[[0],[1],[3],[4],[5],[2],[11],[6],[17,0],[12],[8],[9],[10],[1,4,1],[7],[4,16],[13],[14,2],[14],[1,0,5,10,6],[1,4],[23,5],[25],[12,17],[8,18,2],[5,6],[5,9],[21],[9,5],[6,7],[32],[0,25],[10,26],[18,0],[18],[7,0,13],[16,20,30,4],[34,30,4,8,1],[19,8,1,7],[2,1],[2,0,10],[35],[3,14],[36,3],[7,0,7],[19,7],[19,4,8,7],[37],[6,8,1,11,7],[2,1,11,5],[7,11,0,5],[0,0,5,31,10,14,21,3,22,6,23],[24,21,3,22,6,23,2,32,15,16,17],[4,32,15,16,17,37],[38,16,38],[39],[40],[13,3,2],[26,6,23,2],[4,2],[26],[0,6],[13,9,2],[13,2],[0,23,9],[0,9],[15,5,14,21,3,22,6,12],[15,21,3,22,6,12],[8,3,39,18,2],[27,2],[27],[20,6,12,18,2,15],[20,2,15],[24,15,17],[20,15],[8,9,18,2],[15,12,9],[15],[15,3],[5,6,12],[5,12,9],[21,12],[2,10],[2,31],[6,11,0,7],[6,0,7],[9,7,5],[2,1,11],[7,11,0],[9,0],[41,11],[28,0],[28],[16,4],[42,8],[43,40],[44],[16],[29,20],[29],[45,41,33,27],[30,33,27],[30,27,20],[16,20,34,35,28,4],[46,34,35,28,4,8,24,1],[31,4],[31],[3,28,4,8,24,1,13],[3,8,1],[47,1],[0,14,3,25],[0,3,25],[1,9],[48,2],[49],[3,0,10],[1,29],[50],[1,1],[33,8,24,13,5,3],[10,3,29,26],[10,29,26],[33],[2,24,1,13],[2,1,19],[7,19,0],[2,36],[22,19,14,3],[22,3],[0,42],[22],[2,13],[0,14,3],[0,3],[3,1,19],[3,19,0,10],[3,36],[3,13]]
  let blocks : List (List (ℕ×List ℕ)) := ([5563585641942045642,6225880684132020355,132840282301727516,6972176434641865267,7368736227418749627,185882156278403391,8346058758889631776,194439176303649688,2383858770187008799,397480951189913596,1332598879835098796,10263870503989553645,3575230523225372842,663002250033643983,948416452190479086,668765522388660205,12850802903589861323,14043235171811286680,3974702336210214245,992574993991,15126224143179557154,15660794045495269089,4220558408831781354,16605403318130559924,123838554028532951,127679113258144318,265110883078369128,14515296979408]:List ℕ).map (fun v=>(List.range (if v=14515296979408 then 7 else 9)).map (fun j=>let i:=v/138^j%138; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p22 Good step) [3,2,5,7,11,13,29,17,233,59,397,53,31,47,182220741626429191228872359,30623155553838551357216615987,4633623187189651537119852075019,23941234778739836752837238477161,217383103561574429919639076143649,398522862839757108416695020529761,1442847056384910269100606836405345,25793217383111412703386347396531174] blocks step
  · decide +kernel
  · intro k h
    change k<28 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p20 : ¬∃s∈([([3,7,31,127,223,383,991,1531,3061,8191,262111],[]),([3,7,31,127,223,383,991,1531,3061,8191,524287],[]),([3,7,31,127,223,383,991,1531,3061,8191,1048447],[]),([3,7,31,127,223,383,991,1531,3061,8191,1767943],[]),([3,7,31,127,223,383,991,1531,3061,8191,2029567],[]),([3,7,31,127,223,383,991,1531,7927],[]),([3,7,31,127,223,383,991,1531,8191],[]),([3,7,31,127,223,383,991,1783],[]),([3,7,31,127,223,383,991,7927],[]),([3,7,31,127,223,383,991,8191],[]),([3,7,31,127,223,383,1531],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[8388540,1566972,1048572,456444,33554364,2097144,233832444,452593404,129892284,3623052,196092,3109464,4294967293,100290600,97980,262140,262141,1048440,32760,253884,2030844,58425084,1048573,2096892,15744,126972,25068540,126924]
  let p : Array ℕ := #[524287,131071,228223,1048573,783487,1767943,2029567,8191,2096893,262111,524221,16381,1554733,126943,3967,12241,63463,97927,48991,3061,7873,6121,7933,24481,1811527,16777183,1048447,7927,1783,4194271]
  let table : Array (List ℕ) := #[[0],[4],[1],[7],[8],[5],[3],[2],[1,0],[12,1],[13],[0,3],[2,2],[3,1],[5,4],[1,10,0],[6],[9,3],[11,4,3],[17],[6,5,6],[12,1,0],[6,5,6,8],[7,8],[8,8],[4,8],[15],[10,7],[10,11],[10],[18],[16],[9,2,0],[0,0],[0,24],[0,12],[9],[1,9,0],[2,9],[6,10,0,5,6],[6,0,5,6],[4,3,5,6],[6,3,5,6,25],[4,26,3,5,6],[4,3,5,6,8],[13,5,6],[14,7],[15,11,18],[15,18],[14,11],[14],[10,27,7],[24,28,19,14],[14,19,14,20,7],[25,14,21,20,7],[19,21,22,7],[19,22,7,15],[2,7,15,16,1,2],[16,7],[3,23,16,17,1],[2,16,1,2],[9,1,2,0],[26,0],[20,0],[20],[3,17,1],[1,1,2,0],[11,2,0,4],[0,0,4,12],[0,4,3,12],[21,29],[21],[9,12],[2,15,11,13,1,2,9],[22,1],[22],[2,1,2,9],[1,2,9,0],[11,10,0,4],[11,0,4],[11],[23,4],[23],[2,2,9],[3,23,17,13,1],[2,13,1,2],[2,1,2],[3,13,1],[27,7]]
  let blocks : List (List (ℕ×List ℕ)) := ([3982826101763238,79150753944356903,15887007077666522,99124543648090340,3985848618217671,181530457837025862,111444360943558280,214946068707822476,128699105209419565,19934915688249311,23935192630438569,276082436758421504,134604897750335231,47330091948826341,306516608304869583,17395048670466,32197385300122271,32175077250092453,20306244708393257,75654479259773235,47551199933187541,23891415491032647,88]:List ℕ).map (fun v=>(List.range (if v=88 then 1 else 9)).map (fun j=>let i:=v/89^j%89; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p21 Good step) [3,2,5,7,11,13,29,17,47,113,31,83,71,313,560936785,2676722081,3399310139,7997133801,23406894017,28788286807,74996402966,376231710853] blocks step
  · decide +kernel
  · intro k h
    change k<23 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p19 : ¬∃s∈([([3,7,31,127,223,383,991,1531,3061,6121,12241,391711],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,524287],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,1566847],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,1767943],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,2029567],[8191]),([3,7,31,127,223,383,991,1531,3061,7927],[]),([3,7,31,127,223,383,991,1531,3061,8191],[]),([3,7,31,127,223,383,991,1531,7927],[]),([3,7,31,127,223,383,991,1531,8191],[]),([3,7,31,127,223,383,991,1783],[]),([3,7,31,127,223,383,991,7927],[]),([3,7,31,127,223,383,991,8191],[]),([3,7,31,127,223,383,1531],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967292,4294967293,233832444,129892284,33554364,452593404,12534732,4294955005,137437904892,51348788220,8522825724,4256310427644,4398012891132,1073733612,66584064,3711636972,3535884,401111484,17045521404,17592135712765,25677333180,1630324050492,4294410240,200556540,6218424,262141,4026912,33554365,52587579572220,6522042628224,3707647295484,67108332,231727838220,1604649624,710169232380,2097144,905187324,4294955004,28283532,1048572,2097145,100290600,41199604834305,140737085636605,281474976710656,247219023527936,23004463063040,34374279692288,32220675784705,107518358921217,296839851515905,2199006478332,26061090250753,77110270320641,70368744177665,301131999240193,1387049280,693524640]
  let p : Array ℕ := #[2147483647,1767943,2029567,4261412863,116916223,536866807,16777183,200581207,1048573,6267367,131071,3109213,4194271,233803903,401162407,524287,2096893,67108351,173381161,12838666591,802324813,262111,1048447,64946143,8191,50145301,16381,8522760703,346762321,783421,1566847,2013457,33292033,532610821,2147477503,17043546271,33554167,693524641,14141767,452593663,68718952447]
  let table : Array (List ℕ) := #[[0],[3],[1],[2],[5],[7],[4],[6],[11],[1,16],[2,1,2],[9],[0,5],[13],[1,26,10,21,22],[6,1,2],[3,9],[17],[3,6],[16],[4,11],[24],[25],[1,24,10],[26],[27,8],[8,19],[28],[29],[18,3],[20],[1,8,6],[14,12],[31],[0,20],[12,3],[12],[9,3],[33],[0,7,5],[21,3],[22,7],[2,15,29,1,2],[4,29,8,1,2],[35],[16,8],[6,8,1,2],[2,8,1,2,9,6],[36,1,2,9,4],[37],[5,9,6],[17,6],[0,9,6,23,4],[0,4],[2,6],[5,6],[2,1,2,9],[5,9],[4,8,30,1,2,11],[23,30,1,2,11],[23,11],[3,11],[4,1,2],[38,24,10,15,31],[1,24,15],[39],[40],[2,8,31,38,6],[0,6],[41,26,10,21,15,22,1,2],[1,15],[14,21,22,1,2,12],[14,1,2,16,12],[18,12,32,17,4,18,39,33,0,3],[8,33,0,3,27,19],[19,34,0],[42,0],[43],[19],[8,3,27,19],[19,34],[44],[45],[20,0],[8,19,35],[30,35],[30],[8],[2,36],[15,12,32,25,23,17,4,18,7,13],[0,25,23,4,7,13],[32,4,7,13,0],[32],[0,7],[46,0],[47],[0,23,17,4,14],[0,17,4,14],[10,14,0],[8,20,0,3,27],[48,0],[49],[50],[51,40],[0,4,14,5],[10,14,5,0],[12,5,20,0,3],[52,0],[53],[54,0],[55],[9,0,3],[0,5,20],[0,14],[15,17,4,18,7,13],[15,4,18,7,13,5],[10,5,0],[21,0,3],[10,0],[10],[0,28,5],[0,5,37],[0,37],[34,0],[34],[15],[22,28],[56],[13,4,18,7,13],[13,28],[57],[2,36,25],[2,25]]
  let blocks : List (List (ℕ×List ℕ)) := ([4508907990728788283,4706415047876953909,404426219304409290,293394179824427,100907574143288743,5621921315457298442,1022822046146718877,633098625069871426,100907029084403863,2301547337722895080,295931840813664289,542675105178411316,7397516968536395832,2761717376829994596,8581679108903783580,220284810315094022,262817443496917956,9399062658556405242,859646291021526938,10554650673597265068,3704466371600362721,1450008476088,4003046748045830962,12034379403446703472,12238424072855050620,1204300332766634081,12728119432342506003,126098955185]:List ℕ).map (fun v=>(List.range (if v=126098955185 then 6 else 9)).map (fun j=>let i:=v/133^j%133; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p20 Good step) [3,2,5,7,11,13,29,17,19,31,47,233,757,113,3434537087535085519774354051,5526436220311139947740565078917,50216208159660433139989669107758,297779872248408237521818252099171,404364216858707607728022885721385,7236052380763149867634187572052923,8356559043248286250784393120607073,114628852617462990606052609178125941824129] blocks step
  · decide +kernel
  · intro k h
    change k<28 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p18 : ¬∃s∈([([3,7,31,127,223,383,991,1531,3061,6121,12241,131071],[8191,524287]),([3,7,31,127,223,383,991,1531,3061,6121,12241,131071],[8191,1048447]),([3,7,31,127,223,383,991,1531,3061,6121,12241,391711],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,524287],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,1566847],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,1767943],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,2029567],[8191]),([3,7,31,127,223,383,991,1531,3061,7927],[]),([3,7,31,127,223,383,991,1531,3061,8191],[]),([3,7,31,127,223,383,991,1531,7927],[]),([3,7,31,127,223,383,991,1531,8191],[]),([3,7,31,127,223,383,991,1783],[]),([3,7,31,127,223,383,991,7927],[]),([3,7,31,127,223,383,991,8191],[]),([3,7,31,127,223,383,1531],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967292,3208904700,4294967293,4294955005,2147466684,6571836768120,233832444,67108332,1073733612,134216700,129892284,200556540,274844090365,66584064,8522825724,12835618812,231727838220,102684949500,4256310427644,6729560850558972,1853823631884,17592135712765,33784464019452,33554365,52574694144972,452593404,420597557100540,558547628720124,3620747244,2773417992,274875744252,3285918384060,72057594037927936,140737085636605,18014398509481984,76074715512832,137403380637697,215906464194561,308718290698240,281474976710657,281474976710656,100251842428928,105149388292092,100347033329665,17177755645,52955668717461504,1818116402543599616,4611686018427387900,93291450757472256,267892820557825,905187324,22015288926209,48058248142849,92733532389377,19287525912829952,19293577817366528]
  let p : Array ℕ := #[116916223,2147483647,4194271,536866807,100278271,16777183,2096893,2199006445567,1048573,33554167,3109213,64946143,33292033,226296703,8588877823,2128155213823,67108351,51342474751,1767943,2029567,3285918384061,1604452351,1810373623,6417809407,4261412863,1642959192031,391711,1566847,2147477503,1048447,26287347072487,452593663,1073733343]
  let table : Array (List ℕ) := #[[0],[1],[2],[3],[2,8,6,5],[7],[0,0],[6],[8],[4],[2,5],[9,2],[0,0,3],[5],[11,9],[11],[12,14],[1,3],[17],[24],[13,26,27,18,19,10,2],[10],[13,10,2],[27],[14],[1,10,2,12,11,16,4,0],[10,2],[1,11,4,0],[15,4,0,21,1],[16,1],[16],[15],[12,8,6,5,1,14],[31],[1,16,4,0],[1,4,0,3],[18,3,24,17],[19,20],[8,4,0],[0,3],[20],[21,28,1],[22,25,15,7],[5,15,7],[5,7],[34,7],[22],[21],[23,29,8],[23,8,6],[3,6],[23],[13,18,19,2],[9,2,12],[25,9],[4,13],[25],[10,2,12],[6,9,11],[4,11,0],[4,0],[9,18,19,2,12],[6,9],[1,10,2,12,16,4,13],[1,4,13],[35,21,22,1,23],[26,22,1],[12,1,14],[26],[36],[37],[38,1,23],[39],[40,23],[41],[1,4,13,3],[0,13,3],[28,3],[14,22,1],[14,1],[0,13],[28],[29,9,11,0],[29,0],[30,1],[30],[10,9],[42,1,17],[43],[44],[18,17],[45,25,15,7],[19,15,7,20],[19,7,20],[46,30],[47],[32,7],[48],[32],[49],[50,9,0],[4,0,31],[20,32,1],[20,1],[17,1],[33],[18,3,1,24,17],[51,1],[52],[53],[33,1],[54],[55],[2,6]]
  let blocks : List (List (ℕ×List ℕ)) := ([1524892363843659324,271877020569205224,59558590029676083,143905024467715208,57690756654735796,2000966899320744808,2186895579889691759,28813409724504965,291776017247624942,143634633046814002,172922220072003920,178978626296361348,36978186973640864,2547827798501359720,565970029384869664,24846798562013239,1115594855378520215,143654392581878448,2340628531679873,86383205888833076,1171130421000522759,3034027928746319162,381941413251883271,1237225765220346595,32780625839761874,85841401614229,3227206849361406476,2]:List ℕ).map (fun v=>(List.range (if v=2 then 1 else 9)).map (fun j=>let i:=v/114^j%114; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p19 Good step) [3,2,5,7,11,17,31,13,233,47,19,29,23,13367,386175425738040830554621999504397915,42079508878130663511101965454503644526,77500176345240625805746679729210283229,160751439361670980219620012001886427169,34676852200723728275619689905318543387991,47751291009689796124955551011159079374899,1194555741513756451417911446706826400753159,912308285882166528251557013119923651001389249] blocks step
  · decide +kernel
  · intro k h
    change k<28 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p17 : ¬∃s∈([([3,7,31,127,223,383,991,1531,3061],[]),([3,7,31,127,223,383,991,1531,7927],[]),([3,7,31,127,223,383,991,1531,8191],[]),([3,7,31,127,223,383,991,1783],[]),([3,7,31,127,223,383,991,7927],[]),([3,7,31,127,223,383,991,8191],[]),([3,7,31,127,223,383,1531],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[67108332,4294967293,1604448252,2147466684,4294955004,129892284,66584064,4294967292,87350880,452593404,3208904700,33554364,4294955005,134216700,233832444,100277244,8522825724,231727838220,33554365,549685559293,1048572,12835618812,3285918384060,262141,102684949500,262140,3109464,4026912,524221,905187324,67108333,821476458492,401111484,14965233852,4256310427644,200556540,1566972,6218424,3535884,2097144,2096893,134216701,2097145,783420,105149388292092,17592135712764,1073733612]
  let p : Array ℕ := #[116916223,4194271,1767943,2029567,33554167,64946143,2147483647,524287,33292033,16777183,536866807,6267367,131071,1048573,3109213,100278271,2147477503,16381,1566847,226296703,67108351,4261412863,51342474751,262111,1048447,524221,7927,8191,12241,391711,2096893,783421,1604452351,6121,783487,24481,97927,43675441,50138623]
  let table : Array (List ℕ) := #[[0],[1],[12],[4],[2],[3],[5],[7],[15],[8],[9],[10],[9,4],[2,0],[22],[0,9],[0,11],[6],[13,1,8],[5,1,8],[14,4,5],[17],[16],[14],[4,0],[19],[13,1],[3,5,0],[3,0],[11],[20,12],[8,2,3],[30],[1,25,7],[1,7],[18,13],[6,2,3,1,11],[6,1,11],[2,19],[2,5,0],[13,8],[21],[4,0,10],[19,6],[34,22],[10,10],[3,19],[7,0],[11,14,1],[11,1],[6,14,1],[25,33,26,27],[23,27],[25,26,28],[23,17],[20,28,12],[23],[36,7],[26,34,13],[27,13],[27],[26],[37,35,36,12,29,7,18,2,3],[28,17,12],[38,7],[39],[28],[40,17,12,23,7],[20],[8,7,2,3],[11,13,2,3],[41,23,24,1],[29,2,3,37,38,0],[29,0],[15,9],[8,9],[8,12,7,2,3],[8,12,2,3],[42],[18,24,13],[18,13,30],[12,30],[18],[1,17,23,7,24],[43],[6,29,7,18,2,3,14,1],[6,7,31,2,3,1],[6,31,2,3,1],[7,1,11,8,5,20,0],[31,5,0,6],[31],[7,20,0],[16,0,10,6],[17,6,21],[17,21],[7,0,10],[7,10],[14,11,4],[14,4],[32,0],[32],[1,25],[11,13,18,2,3,14,1],[6,18,2,3,14,1],[10,14,1,8,5,20,15,0],[10,5,15,0],[21,15,0,32,16,6],[33,16,6],[17,6],[33],[21,6],[24,16,6],[44,6,22],[45,22],[10,20,15,0],[10,15,0,10],[24,10,16,6,21],[24,21],[16,16,6],[16,6],[4,32],[46,15,0],[4,10],[35,4],[35],[11,2,3,1],[13,1,9,8],[9,9,4],[5,1,9,8],[14,9,4,5],[7,4,5,0],[5,8],[5,1,9],[5,4],[6,2,3,1],[5,1]]
  let blocks : List (List (ℕ×List ℕ)) := ([6955268333690629395,7898473972879171108,3635844439927839102,354145055245604560,4044759302785704266,1060685576776083827,10020682975811595023,1989677393132272145,1420002811790330533,471661406824749766,10300923996897321901,313817487266743122,902450059614685581,2726349077467699199,1555127859549202418,12142894726664263012,118569934485474441,13011665013381611787,5015103402172195640,5171090968212073356,1290714714084876414,5269126821899341424,14736709287705656203,14988995600699521078,825557951238728785,708195238267048507,5642641462109748751,3436147177014148540,2357089619417191373,3085905938607100475,164515831597696]:List ℕ).map (fun v=>(List.range 9).map (fun j=>let i:=v/136^j%136; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p18 Good step) [3,2,5,7,11,17,31,13,47,233,113,29,71,3461,2992655961502954832291,12879354002488032868691073,82451361230174717422131193,1108589216860921416344763082,83805998943669781501603275239,165325966982811420910300395563,866582447651154821434361964751,47515999761947524923405227235145] blocks step
  · decide +kernel
  · intro k h
    change k<31 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p16 : ¬∃s∈([([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[50166780,33554364,58425084,1605337020,129892284,398204940,4294967293,776801292,4294955005,115937724,4294967292,4294955004,776813184,8388540,4256310427644,33554365,3623052,67108332,6068880,6270972,134216701,57968892,4059132,15852,262141,1048572,2147466685,7164,16380,7932,8388541,137437904893,4398012891133,1073733612,2600,5340,16381,15744,196092,97980,32761,2096893,456444,84295397195777,140736412254205,67108333,2097145,115937784,2097144]
  let p : Array ℕ := #[2029567,4194271,524287,29212543,33554167,64946143,1048573,67108351,1811527,228223,262111,1048447,25083391,2096893,33292033,131071,16381,16777183,28984447,991,1783,524221,2147483647,57968893,3135487,7927,8191,57968863,223,383,433,743,761,1777,1531,3061,195967,4261412863,7419985921,3034441,167,191,2671,3463,1487,1523,3967,48991,536866807,802668511]
  let table : Array (List ℕ) := #[[0],[1],[4],[2],[5],[3],[8],[2,1],[12],[19],[7],[0,0],[14],[10],[4,4],[13],[9],[17],[1,1],[6,4],[26],[3,3],[10,5],[11],[15,6],[6],[4,3,4],[6,13],[6,16,10,11],[21],[23],[25],[1,6,0],[7,0,12,3],[0,17],[3,5],[6,2],[6,21],[5,14,7],[5,7],[9,4],[33],[18,0],[22,2],[34,40,41,28,29,30,31,32,19],[35,19],[23,42],[27,28,30,19,33],[36],[28,43],[28],[27,33],[29],[29,29,31,32,19,44,45,20],[37,19,34,20,46],[38,34,20,25,26],[39,20,35,25,26],[24,26],[16,35,25,47,15,36,9,2],[40],[24,16],[24],[41,16,15,10,2],[42,15],[25,9],[0,9,2,8,0],[20,10,2,11,1],[0,2,0],[20,21,1],[7,2,0,12,3],[30,13],[30],[20,13,1],[10,12,3,5],[3,3,5],[31,1,7,22],[32,48,22],[14,49,22,37,38],[43,22],[44],[14,37,38],[32],[31],[45],[1,6,8,0],[0,8,0],[7,0,12,27],[20,10,11,1],[3,27],[11,12,18,5],[3,18,5],[3,23,5],[11,23,5],[11,5],[1,0],[6,21,2],[0,15,9,2,8,0],[0,15,9,8,0],[46],[15,11,6],[15,6,13],[8,13],[7,15,9,8,0,12,18],[3,18],[3,23],[47],[15],[16,36,9,2],[13,9,2,8,0],[6,16,10,2,11],[13,2,0],[1,6,0,1],[5,0,1,3,14,7],[2,1,17],[4,17,3,4],[2,0,1],[5,2,0,1,3,14,7],[5,1,3,14,5,7],[5,14,5,7],[5,3,4],[5,4],[1,6,8,0,1],[21,8,0,1],[12,0,1,27,7],[9,1],[12,7],[4,1,18,14],[4,23],[11,5,7],[11,7],[17,18],[1,0,1],[9,1,17],[9,17,4],[13,0],[18,2,0],[1,6,0,39,24,1],[2,0,39,24,1],[2,24,1],[1,24,1],[18,6,8,0],[18,8,0],[16,9,2],[2,0],[16,6],[16],[22,6],[22],[48]]
  let blocks : List (List (ℕ×List ℕ)) := ([12471748225453559014,14428360110891339034,16384969573259829247,2437733781018457592,17607854390938901875,19319889804400023409,5353626144544364798,20541978780105213776,1358373818238571954,22358230292612667942,2673918340061926490,5889203934367267205,122208732697239,24454916490033955079,1385368079585990103,27145483922753043529,985199677264169397,3404374257815253929,6328982521037525690,28467696219329134865,3194069111021002896,9238105631934592699,3691032662231447217,30394783798767717351,31303069099900314128,32527011752080935972,32554937089833382191,3443568606837498443,33772894204673179781,2188057996198562692,34511550150205467291,35540220791401910356,22199]:List ℕ).map (fun v=>(List.range (if v=22199 then 2 else 9)).map (fun j=>let i:=v/149^j%149; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p17 Good step) [3,2,5,7,11,13,17,31,47,23,113,233,19,29,358040116526755906,867514000424846387,15190294677717223163,141139784960679222755,401055159132258106469,18695805071097527480343,57956966441824602201079,189352707293000609203807] blocks step
  · decide +kernel
  · intro k h
    change k<33 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p15 : ¬∃s∈([([3,7,31,61,1951,8191,16381,21503],[]),([3,7,31,61,1951,8191,21503],[]),([3,7,31,61,1951,15607],[]),([3,7,31,61,1951,21503],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[8388540,262140,1048572,33554364,117403644,2097144,1048573,4193784,2096892,93660,4294967293,1048440,67108332,134216700,14675964,49140,1376172,172020,524220,57324,32760,126972,262141,253884,10829772,15852,62460,33554365,767279100,999420,171980,16381,126924,693105660,1353720,499452,7991292,4294955005,2652,5292,2640,7932,86638332]
  let p : Array ℕ := #[524287,1048573,131071,8191,16381,31231,127,676861,28663,262111,524221,4194271,1048447,338431,249727,2096893,5414887,7337983,991,172021,46831,33554167,24571,86011,688087,21503,3583,16777183,6143,10247,331,661,1321,3967,7933,63463,2647,7927,1327]
  let blocks : List (List (ℕ×List ℕ)) := ([
    [[35,23,2],[2,2,19,14],[16,19,14,0],[36,14,0],[0,0],[0,1],[0],[5],[16,0]],
    [[5,24],[5],[16],[2,14],[2],[2],[2,14],[2],[17]],
    [[1,25],[17],[17],[26,3],[26,4],[1,5],[1],[9,26,3],[9,3,8]],
    [[18,4,8,20,2],[6,6,2],[19],[6],[4,20,2,9,0,12],[6,6,2],[1],[6],[10,6,0]],
    [[18],[27,1],[37],[10,6,2,0],[11],[4,10,0],[4,0],[3,1],[4]],
    [[3,1],[4],[4,10],[27,1],[4],[3,12,1],[4,1,15,27],[10,6,2],[7]],
    [[7],[10,6,2],[3],[3],[4],[4],[4,15],[4],[8,2,9,0]],
    [[8,9,0],[0,10,0],[0,0],[3,1,11,17],[13,11,17],[12,17],[28,21],[28],[13]],
    [[3,17],[3],[3],[0,1],[14,11],[14],[0,12,1],[7,1],[0,15]],
    [[0],[0],[14,10,0],[14,0],[5],[5],[8],[2,9],[11]],
    [[9],[9,4],[9],[19,28,3],[15,3],[1,4,22,8,5],[1,22,8,5],[1,8,5],[29,5,2]],
    [[2,2],[2],[29],[2,2],[2],[1,5],[1],[1],[1,8,5]],
    [[1,5],[1],[1],[1,5],[1],[1],[19,4],[30,8,5],[1,5]],
    [[1],[30],[15,3],[15,4],[15],[20,29],[20],[38,6,30,18],[31]],
    [[39,31,18],[21,18,32,33,3],[31,6],[40],[22,6,3],[41],[22,4],[6,2],[6]],
    [[23,34,3],[32,3],[18,4,35,2],[22,6],[32],[2,2,9,13],[8,9,13,0],[0,13,10,0],[0,10,0,7]],
    [[0,0,7],[0,7,1],[3,1,11,16],[13,11,16],[33,16,21],[10,6],[12],[33],[13]],
    [[3,16],[3],[3],[42,11],[12],[0],[0,7,1],[0,1],[24,11]],
    [[12,16],[12],[0],[0],[0,0],[0,1],[0],[0,1],[0]],
    [[8,0,7],[0,7,12,1],[0,12,1],[0,1,15],[0,15],[0],[0],[0],[7,1]],
    [[7],[0],[0,12],[7],[8],[11,13],[34,10,0],[34,0],[5,7]],
    [[24,1],[24],[5,7],[5],[2],[2,9,13],[11,13],[11],[2]],
    [[23,4],[23],[21,4],[21],[25,36],[1,37,3],[1,3],[1,4],[1]],
    [[20],[25,38],[25]]]: List (List (List ℕ))).map (fun c=>c.map (fun r=>(b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p16 Good step) [2,3,5,7,11,29,13,59,47,17,19,397,31,41,19892263,27697163,253637331,296718517,576137665,706634863,2848383293,10454479498] blocks step
  · decide +kernel
  · intro k h
    change k<24 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p14 : ¬∃s∈([([3,7,31,61,1951,3583],[131071]),([3,7,31,61,1951,6143],[]),([3,7,31,61,1951,8191],[]),([3,7,31,61,1951,15607],[]),([3,7,31,61,1951,21503],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[8388540,998844,33554364,3669984,127852284,67108333,29360124,234880764,11009340,4294967293,22015584,4294955004,3579867132,2097144,2096892,2752344,33554365,1747980,704597964,4294955005,262140,1048572,3220566012,5993072,1073733612,44037372,4193784,8388541,1048573,1572540,499452,344060,2621972,6291440,22019964,1572860,1376172,67108332,88055804,2147466685,352223180,352223172,4294967292,1073733613,31212,2097145,262141,172020,2752004,7338684,67096572,1835004,524220]
  let p : Array ℕ := #[1048573,524287,917503,131071,499423,127,688087,873991,8191,67108351,1376173,4194271,524221,5504671,786431,786271,262111,21503,15607,63926143,1048447,24571,16381,172031,393143,1834993,1376003,172021,2096893,6143,28663,85991,249727,749183,3995647,7337983,33554167,44027897,95895551,11007793,86011,22018687,536866807,44037373]
  let table : Array (List ℕ) := #[[0],[0,0],[5],[4],[7],[1],[2,0],[12],[13],[9,5,8,3,1],[0,6,0],[0,10],[15],[22],[0,1],[24],[0,0,10],[27,1],[21],[10],[6],[16,0],[29],[17],[10,7,2],[3,2,0],[3,7,2,0],[3],[23],[33,0],[9,5],[8],[11,9],[18],[2],[25,13],[37],[0,20,0],[26],[0,1,6],[14,6],[14],[1,16],[8,1],[16,0,11],[19,11,9],[38,29,8,18,30,31,32,33,14,34,35],[19,36],[39],[40,37,38],[41],[42],[43],[16],[20,8,18,21],[28,5,3],[44],[45],[1,21,3],[6,3,4,1,15,7,2],[28,5,8],[6,1,15,2],[6,15,2,0],[10,2,0],[10,2],[6,15,2],[6,2,39],[19],[9,5,8,3],[6,15,7,2,0],[10,7,2,0],[30,3],[30],[20,18,22,17],[31,22,17,3],[21,17,3,23,24,4],[46,5],[47],[17,23,24,4,1,14],[0,4,1],[17,4,1],[3,1,2],[0,25],[48,1,14,2],[3,14,2,0,26],[49,25],[50],[23,0],[3,26],[3,2],[32,14,7,2,0],[32],[51,7],[34,4,1],[34,1],[35,1],[35],[52,40,3],[1,3,27,16],[36,27,16,4,1],[14,16,4,1],[0,4,12,1],[0,12,1],[2,0,11,13],[4,11,13,41],[11,19,9],[11,42],[11],[11,43,19,9],[18,19,9],[18,9],[2,13],[25,11,13],[8,11],[0,1,20],[0,0,28],[0,28],[26,0],[0,4,12,1,6],[0,12,1,6],[15,0],[36,1],[8,4,12,1],[8,12,1],[8,0],[31],[20,17]]
  let blocks : List (List (ℕ×List ℕ)) := ([136424678640183270,3546500274510507141,4092198978565068049,439884748817404753,4400503560530247048,1500863846169635177,477003750174584462,277729789980761244,612836843408831247,5047171721510546183,67679913363557441,1942689472171832,1736991577769315989,370184700951699,532915847101747,6294185811273930175,6752480220237389370,7122548085975205566,2292360020916276422,7580302922744966367,87009354383609092,2571658931571671130,1088300107765284866,5929101933885330,46685897498986,8195097856592830462,8415162841933741306,8462245053380690399,126]:List ℕ).map (fun v=>(List.range (if v=126 then 1 else 9)).map (fun j=>let i:=v/127^j%127; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p15 Good step) [3,2,5,7,13,11,29,47,59,19,31,233,397,17,1276531040066,354258770878959,1769643300857653,2125849353123995,5010511741029937,5540873134354877,4101559434565595939,5815445202175452361] blocks step
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p13 : ¬∃s∈([([3,7,31,61,1951,3583],[]),([3,7,31,61,1951,6143],[]),([3,7,31,61,1951,8191],[]),([3,7,31,61,1951,15607],[]),([3,7,31,61,1951,21503],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967293,67108332,8388540,4294967292,3757047804,117403644,1073733612,8183087100,274875744252,14675964,134216700,33554364,127852284,704421372,17592186044417,511442940,1048573,4091527164,2147466684,3145212,67096573,25765609212,1789550844,805300220,1408842744,50323452,70368744177665,70368188366844,2097144,12582872,262141,255720444,17592135712765,3847209388092,1022885880,201293820,998844,1572860,22013180,88052700,2751644,687924,12284,171980,33554365,33821856817153,27061435645953,27052406169601,76234865541121,1125899906842625,50134690676737,50088231534593,77592546295809,70368744177664,562948879679484,58001687928833,76581059772417,17592186036224,92348097183744,233270085263360,103071041150976,17592186044416,21707472084992,32082822422528,23508336631808,5503292,4294955004,24436784807937,262140]
  let p : Array ℕ := #[2147483647,4194271,33548287,67108351,1048573,127860223,16777183,100646911,16381,7337983,33554167,25161727,1878523903,262111,1048447,524287,255721471,63926143,131071,536866807,511442941,786431,1375823,1572607,2751647,1073733343,11986147,28663,3995647,2996537,6291437,11006591,15607,249727,894775423,499423,3145721,58701823,352210687,8182546303,127,8191,6143,24571,2147477503,137437872127,85991,2096893]
  let table : Array (List ℕ) := #[[1],[2],[0],[0,2],[3],[6],[0,8,13,14],[12],[4],[7],[5],[8],[5,1],[10],[9],[13],[24],[18],[14,0],[20],[7,0],[15],[1,6],[11],[16,18],[16],[10,1,9],[0,4,6,2],[25],[6,7,5],[21],[3,19],[14,2,0],[6,5],[8,0],[4,20],[22,16],[34],[1,9],[28],[11,4,1],[13,17],[39,1],[29],[23,3],[16,40,41,18],[42],[43,42,32,27],[30,8],[19,32,43,27,18,33,15],[30],[9,33,15,23,28,1],[20,15],[4,23,1,9,11,3,7,5],[44,4],[31,9,10],[17,10,5],[32,2,44,0],[18,5],[45],[32],[31],[25,9],[17,11,3,7,5],[46],[17,5,19],[21,19,0],[21,0],[17],[17,5],[47],[48,2,0],[49],[4,3,5],[4,5],[10,4,23,28,1,9,6,11],[4,1,9,6,11,3,7],[4,3],[50],[4,7,19],[51],[3,12],[22,9,6,11,10,7,16],[7,11,10,7,16,34,12,0],[8,20,12,0],[26,0],[33,12,45],[52],[33],[22,10,16],[7,7,16,34,25,12,0],[18,20],[53,20,25,12,0],[26,2,0],[54,25,12],[55],[56],[27,12,0],[27,0],[26,2],[57],[27],[58,0],[59],[60],[61,25,0],[62,0],[63],[64],[7,12,0],[35,6,11,3],[15,11,3,7],[3,3,16],[3,16,19],[3,20,19],[15,7],[15,3],[35],[10,11],[9,28,1],[9,1],[19,15],[9,4,23],[9,23],[19,4],[19],[36,27,46,18],[37,18,35,15],[65,35,15,21,22],[2,15,21,22,24,29],[38,21,4,22,24,29,36,1],[2,4],[0,47],[66,10,37,17],[23,22,24,29,1,30,31,37,17,3],[12,1],[13,10,17],[5,1,26],[1,26],[1,30,31],[23,17,3],[12,1,6],[13,6,10,17],[3,10,17,38],[8,38,0,39],[14,8,13,14,0],[67],[8,39],[11,1],[11,1,26],[1,26,6],[5,10],[11,31],[2,21,4,22,24,36],[29,22,24,1],[10,1],[38,30],[37,15],[40,21,4],[11,4],[40],[28,21],[41,18],[41],[36],[68]]
  let blocks : List (List (ℕ×List ℕ)) := ([13925427357735790573,33061113613510474899,15614275222636996112,1949174831471230658,17403217067692248582,2554424926714482878,2998164550195163840,11219528932568926833,45821670779253897595,1165310661319106742,50463555388794794669,5220961929676572152,52594516886094874377,56844449496786659109,62065180989696860847,20788576787650260434,18272539045388107271,12511681267463256628,7496427035249063797,8502013359865656086,3913780208081103114,1615405513990700361,77842714739482875078,145904464978464482,24814282725800232072,3494465520720273389,3035869581528786189,83052962104106746067,9263845348841213489,87005563364111693287,13789457200945426008,42537227982814840,579851016011599071,92291970953930640243,20923415310299]:List ℕ).map (fun v=>(List.range (if v=20923415310299 then 6 else 9)).map (fun j=>let i:=v/166^j%166; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p14 Good step) [3,2,5,7,11,41,17,31,19,233,47,23,13,29,2736812996321237681642583329482799,11734921152398529496617968638941591333,228851186377551583738800075608953785587,20855969165316757319174676310070443940641558,24343298880839205611207918759346384677514259,204554893670344857584185779017277557928547531,50210605349663725730448968781164082465259268315,79766082428605122607073905034137253497820690720323] blocks step
  · decide +kernel
  · intro k h
    change k<35 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p12 : ¬∃s∈([([3,7,31,61,223,383,1531,1951,3061,6121,131071],[127,8191]),([3,7,31,61,223,383,1531,1951,3061,6121,249727],[127,8191]),([3,7,31,61,223,383,1531,1951,3061,6121,524287],[127,8191]),([3,7,31,61,223,383,1531,1951,3061,6121,783487],[127,8191]),([3,7,31,61,223,383,1531,1951,3061,8191],[127]),([3,7,31,61,223,383,1531,1951,3061,15607],[127]),([3,7,31,61,223,383,1531,1951,3061,131071],[127]),([3,7,31,61,223,383,1531,1951,8191],[127]),([3,7,31,61,223,383,1531,1951,15607],[127]),([3,7,31,61,223,383,1531,3061],[127]),([3,7,31,61,223,383,1531,8191],[127]),([3,7,31,61,223,383,1783],[127]),([3,7,31,61,223,383,1951],[127]),([3,7,31,61,223,487],[127]),([3,7,31,61,223,1783],[127]),([3,7,31,61,223,1951],[127]),([3,7,31,61,383],[]),([3,7,31,61,487],[]),([3,7,31,61,853],[]),([3,7,31,61,1951],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[233832444,25071612,262140,4294967293,134216700,4294967292,67108332,511442940,8388540,7991292,62460,196092,1048572,33554364,1073733612,97980,33554365,4294955005,1065221641,262141,8388541,195852,16381,4260868285,4091527164,8521777213,17177755645,274844090365,12836666364,32760,31212,10700,12284,3060,67436467748865,74949894119425,1566972,50529415585793,70368744177665,2147466684,1022885880,1048573,499452,11684,5852,7164,6120,5372,16380,998844]
  let p : Array ℕ := #[4194271,1048573,116916223,524287,16381,783487,2096893,33554167,12535807,16777183,67108351,8191,31231,3995647,1048447,15607,262111,131071,127,249727,2147483647,255721471,24481,524221,127860223,4260888607,4261412863,8588877823,511442941,12241,1951,48991,6121,97927,1783,487,853,1531,2687,3583,6143,21503,499423]
  let table : Array (List ℕ) := #[[0],[6],[1],[2],[4,0],[5],[3,6],[7],[8],[9],[2,12],[3,4,16,3,14],[12],[0,10],[0,7],[18],[7,2],[11],[22,18],[8,1],[23],[4,5,0,8],[26,25,26],[27,27],[17],[9,5,1],[13],[1,0],[0,8,9,7],[5,10,2],[14,2],[14],[5,28],[4],[9,1],[15],[29],[32],[8,3],[1,19,3,5,13,0],[1,3,5,0],[3,23],[1,5,1,0],[4,0,8],[3,23,3],[16,14,1],[16,1,6],[17,6],[16],[3,1,6,9],[6,8],[24,8,7,2,24],[3],[25,20],[34],[35],[24,24],[3,4,16,14],[36],[13,1,13,0],[4,13,0],[13,0],[1,13,0],[4,5,1,13,0,8,9],[0,0,8,9,10],[0,9,7],[5,9,10,2],[25,6,20],[37],[38],[7,9,7,2],[5,7,2,21],[5,21],[28,20],[28],[39,21],[40],[7,7,2],[4,9],[7,13,0,10,2],[1,3,5],[1,5,1],[13,1],[19],[41,11,17],[20,3],[20,1],[20],[42],[15,15,4],[15,4],[2,31],[10,32,11],[10,11,29],[2,29,4,12],[21,4,22,12],[21,22,12],[12,17],[2,33],[21],[10,22],[10,4],[10],[10,30,11],[11,11,15],[11,15,4],[11,4],[30,11],[30],[31,34],[43],[44,30],[31],[33,35,36],[45,37],[46],[33],[47],[2,38,39,40,11,15,41],[19,18,11],[48],[12,15,17,19],[19,4],[49,17],[8,42,3],[9,19,3]]
  let blocks : List (List (ℕ×List ℕ)) := ([1292319118739373393,127575987889556821,3137067650437336899,1488457197865078058,1536853697360843203,3841521860658671293,140917802225171710,1782062344265452580,1875585024674423813,1940719669152961290,4461069055668538729,334071901288225115,3557864732059906,65576906863703880,452766224104744918,127386475399909033,233267972030211006,2225355377466179029,811284028538219999,6354312890464946204,6787314589910750920,7107495120334805507,7442305197572050885,7939964456700382152,517958667860397032,191680]:List ℕ).map (fun v=>(List.range (if v=191680 then 3 else 9)).map (fun j=>let i:=v/126^j%126; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p13 Good step) [3,2,5,7,19,17,41,73,13,47,11,31,233,29,16665640222158289,60429266656831522,700361155455366093,1362110126024923933,1656066452790607733,3143150243953220939,175521943623308137735,879492239292445078171] blocks step
  · decide +kernel
  · intro k h
    change k<26 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p11 : ¬∃s∈([([3,7,31,61,223,383,1531,1783,1951,249727,524287],[127,8191,16381,131071]),([3,7,31,61,223,383,1531,1783,1951,524287],[127,8191,16381,131071]),([3,7,31,61,223,383,1531,1783,1951],[127,8191,16381,524287]),([3,7,31,61,223,383,1531,1783,3061],[127]),([3,7,31,61,223,383,1531,1783,8191],[127]),([3,7,31,61,223,383,1531,1951],[127]),([3,7,31,61,223,383,1531,3061],[127]),([3,7,31,61,223,383,1531,8191],[127]),([3,7,31,61,223,383,1783],[127]),([3,7,31,61,223,383,1951],[127]),([3,7,31,61,223,487],[127]),([3,7,31,61,223,1783],[127]),([3,7,31,61,223,1951],[127]),([3,7,31,61,383],[]),([3,7,31,61,487],[]),([3,7,31,61,853],[]),([3,7,31,61,1951],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967293,8388540,4294967292,67096573,33554365,33554364,274875744252,262140,25071612,274875744253,11950140,262141,2097145,4294955005,58425084,4091527164,1914476194812,1566972,57022234620,2147466684,4294955004,29913690540,8388541,127926012,133144765,14590385766972,140737085636604,134071161192444,957238097340,6270972,200671164,524221,999420,66584065,1048572,1048573,31981560,97980,134216700,3563889660,127852284,233832444,255720444,8522825725,34085060605,1125899906842625,1308296446656513,134216701,47791692,2097144,456444,2046816444,4093640700,499452,7991292,382121784,22152054505473,48493963411457]
  let p : Array ℕ := #[1048573,524287,131071,8191,783487,33548287,2147483647,33554167,4194271,66572383,16366108543,499711,191060893,228223,12535807,116916223,127860223,15607,48991,31231,16381,6418333183,3135487,4261412863,16777183,14956845271,17042530303,3061,249727,3995647,6121,12241,5975071,7995391,31981567,499423,5590969921,33292033,100335583,2147477503,478619048671,137437872127,195967,15990781,29212543,1781944831]
  let table : Array (List ℕ) := #[[2],[0],[1],[4,0],[3],[12],[6],[9],[1,0],[7],[13],[5,0],[0,3,2],[15,16],[20],[21],[5],[1,4,0],[10],[8],[26],[16],[11,3],[11],[3,2,1],[22,1],[4,0,8],[33,8],[17,1],[0,3,2,1],[14],[23],[36],[7,18],[11,20],[18],[19],[2,12],[39,14,7,15,12],[8,4,0],[40],[41],[5,0,22],[42,22],[24,8,37,5],[15,38,16],[43,5,7,9,6],[44,23],[16,39,6,25,10],[9,5,7,9,6,23,26],[25,10],[25,6,10],[9,5,7,9,23,26],[16,25,10],[27,10,40],[45,41],[46],[27],[28,10],[28],[0,5],[47],[29,0],[29],[48,27,17,18,2,42,13,28,22,29],[30,29],[30],[10,30,3,19,2,13,11,1],[31,20,2],[32,31,19,2,13],[2,13,4,14],[22],[3,24],[17,13,11,1],[1,11,1,4],[1,1,4],[49,4],[34,11],[17],[31],[35,3,2],[35],[0,3,1],[50],[32],[10,11,1],[14,1],[10,0],[14,11,32,33],[14,43],[2,44],[34],[23,1],[51,0,32,33,24,34],[52,34],[37,20,19],[7,19,18],[37,27,3,17],[53,30,3,17,2],[54,31,17,2,28,1,4],[4],[8,2,35,1,4],[3,1],[38,35,4,8,14],[13,5,9],[0,0,24,5,9],[55,14,7,15],[0,5,9],[18,7,15,45,6,36,21],[6,6,21],[6,21],[18,36,21],[19,15,12],[19,12],[56,6],[57],[6,6],[38],[8,1,4],[24,2,5]]
  let blocks : List (List (ℕ×List ℕ)) := ([606674646314558802,1229242854493,650502764710432850,2496466199074383975,2774642435230754579,173079652060296605,2991306690777384483,1515675155690903,88915527278856552,741007811603189042,3364120107364637048,431306544147266839,135704763774802109,3988525160832625288,692324728819074131,318145998256,4248605171443878815,4301331506077173502,4472896632761394485,43681658468905210,1507190526246627709,56615184847208641,4985640783866884441,57686506903829636,122906646134419]:List ℕ).map (fun v=>(List.range (if v=122906646134419 then 7 else 9)).map (fun j=>let i:=v/120^j%120; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p12 Good step) [3,2,5,7,13,17,73,11,31,47,233,113,29,19,123411918804122059624767569,40665051774526068553810184999,575466718656659099576596652062,398159136220931568019339592629213,408013098855523711503803349418997,1448666223533391389966765598514611,2257291614535102411906303833393505,82246116488171272506059416012466369] blocks step
  · decide +kernel
  · intro k h
    change k<25 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p10 : ¬∃s∈([([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967293,4294967292,262141,16381,262140,16380,2147466685,7164,83964,33554364,200671164,1048573,1048572,8388541,32760,1073733612,67096573,133144765,4091527164,5202924,4294955004,31164,6270972,511442940,58425084,1431179923452,6120,732,3564,886524,8388540,3149922300,67096572,57324,5340,2097145,62460,134216701,8183087100,3132060602364,1073733613,66584065,6421479420,102743670780,51371835372,7933,1520,3324,3060,2940,253,1464,1484,6924,12012,15852,20492,21372,524220,1048440,13644,5852,32761,33554365,255720444,274875744253,177253602181121,34797343129601,3058668540,40387321946112,70368744177664]
  let p : Array ℕ := #[8191,16381,524287,33548287,127,4194271,16777183,131071,67108351,29212543,1048573,1951,3995647,33554167,66572383,2147483647,223,1783,487,61,991,383,249727,33292033,127860223,100335583,191,1663,31,6007,2601463,6152191,3583,15583,3061,3135487,7927,1531,367,733,83,167,433,751,41623423,853,228223,255721471,511442941,3210739711,311,643,1471,41,47,163,3967,7933,3463,2687,2927,6143,2671,262111,10687,5347,15607,48991,195967,16366108543,764663233,536866807,23895847,2147477503]
  let table : Array (List ℕ) := #[[1],[0],[6],[3],[5],[3,4],[2,0],[2,1],[2],[14],[4],[15],[13,2],[18,24],[4,1],[7],[11],[0,13],[0,3],[10],[4,0],[11,7],[8,1],[8],[12],[20,8],[9],[4,33,1],[35],[1,9],[37],[0,5,23,3,14,8],[16],[0,3,13,14],[6,14],[0,8],[40],[10,9],[43,49],[44],[45,19,20],[46,26,50,21],[47],[48],[2,36,0],[5,27],[5,37,27],[26,27],[26],[49,28,4,16,38,51],[50],[3,28],[27,16],[27],[5,38,52,17],[3,28,4],[51],[28,39],[28],[5,17],[7,39],[52,53,54,19,40,4,41,26,16,21,42],[8,19,55,20,56,0],[8,57,0],[8,0],[7,19,16,42,43,20],[53,43],[4,58,29,0],[29,29,7],[29],[12,0,7],[19,7,2],[30,2,30],[9,10,30,5,31],[31,30,5,31,3,44,8],[31,44,8],[9,5],[32,6],[32],[9,31],[30],[19,10],[19],[7,20],[54,32],[55,29],[33,36,0],[33,0],[56,40,4,41,26,16,21,18,45,11,59,60,32,61,0],[34,18,11],[57,62,0],[4,0,33],[58,1,7],[12,63],[59],[12,7],[21,64],[34],[7,16,18,45,11],[5,32,65],[21,0],[21],[60],[61,21,18,17,11],[5,18,37,17,11],[62],[36,17,11,34,0],[36,11,34,0],[16,7,2],[22,34,66,67,68,46,22,2],[23,46,22,2,12],[63,10,5],[24,22,12],[13],[16,6],[17,3,13],[17],[17,10,5,6,23,3],[64],[0,6,3,13,14],[65,15],[25,69],[25],[17,23,3],[23,10,12,6],[23],[38,10,12,6,47,70,15],[66,15],[25,48],[67],[39,15],[39],[38],[0,71],[22,22,2],[41,2,5],[24,35],[9,10,35,12],[41,5],[68,35,12,72,9,47],[20,48],[42,73,15],[42,15],[10,12,6,9],[1,6,9,25],[1,9,25],[69,25,15],[70],[1,25],[24,6],[22,2]]
  let blocks : List (List (ℕ×List ℕ)) := ([2174852489525269435,13058162639338005684,15234829169942045224,4161660218920103697,5688502745969645722,1367789035545375247,2175584461629994193,20132321551535768575,3017971205457496961,22036269624398959134,4070438597701781340,7461546469964134601,2746902506170836319,986324187622500360,28293652352299295133,4520880916328360970,8041749757638142443,32102736909389950811,32456994824283970491,8110436810538830114,274264118378706426,35096871847381196456,9794970270647908719,37544385967003082268,38360241932782753828,38652004790152728326,110082466,40306111682214078519,3420179]:List ℕ).map (fun v=>(List.range (if v=3420179 then 3 else 9)).map (fun j=>let i:=v/151^j%151; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p11 Good step) [3,2,5,7,11,17,73,31,23,233,19,13,47,113,92814630604288856635901,171202473634713010447495,2648888847584548515525821,3937506964345093825584859,8023098302134231134065378,318445596543944219094314391,1196701019296211265703526756551,20523286054259644612450251900511] blocks step
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p9 : ¬∃s∈([([3,7,13,103,383,823,1531,8191,131071],[31,127]),([3,7,13,103,383,823,1531,8191,195967],[31,127]),([3,7,13,103,383,823,1531,8191,262111],[31,127]),([3,7,13,103,383,823,1531,8191,524287],[31,127]),([3,7,13,103,383,823,8191],[31,127]),([3,7,13,103,383,1531],[31,127]),([3,7,13,103,617],[31,127]),([3,7,13,103,823],[31,127]),([3,7,13,103],[31,991]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[67108332,134216700,4294967293,4294967292,3371004,8388540,33554364,532575944701,6270972,2097144,4294955004,1099373215740,200671164,1073733612,2147466684,64503805,102742362624,137437904892,1048440,520091581,4160732605,258013705,520093693,549684510972,51365302284,12841317612,51371835372,2096892,16252861,65011453,130022893,33554365,4294410240,32760,16380,12240,4932,9872,15853]
  let p : Array ℕ := #[4194271,1685503,1048573,524287,2147483647,3135487,67108351,16777183,2096893,33554167,991,3967,7873,63487,253951,524221,4261412863,1048447,32251903,536866807,507901,16252861,262111,8126431,65011447,260046847,100335583,2147477503,32505727,3210331393,3210739711,195967,32505793,2147205121,3061]
  let table : Array (List ℕ) := #[[0],[2],[1,0],[9],[5],[4],[6],[14],[7],[12],[13],[8],[3,0,6],[3,9],[3],[1,5,0],[11],[18],[4,15,3],[4,2],[19,21,24],[20],[3,19],[7,16],[15,10,11,12,13,14],[6,0],[10],[4,3],[6,2,1,0],[21],[3,6],[0,7],[3,7,9],[1,1,8,0],[1,8,0],[7,10,11,12,13,14,18,25,4,16],[24],[5,5],[26],[11,4],[17],[6,2,1],[10,1],[4,31,22,3,17],[5,22,3,17,1],[15,10,11,12,13,14,3],[5,15,3,1],[1,3,1,0],[28,20],[1,0,7],[2,20,3,23,28],[29,20,23],[1,1,0],[30,21],[3,0,7,6],[2,20,23,28],[1,15,1,0],[31,2],[15],[7,2,7,18,32,25,4,16],[22,18],[16,0,6,4],[16],[1,17,2,1,0,7],[5,2,1,8],[5,8],[5,1],[32,0,7,6],[16,0,7,6,33,4,29],[23,4],[23],[16,29],[1],[8,15,3,1],[1,3,1,5,0],[22,10,11,12,13,14,18],[8,2,1],[5,1,5],[25,2,1,5,0,7,6,4,30],[25,30],[6,2,1,5,0],[1,1,5,0],[10,0,6,26],[13,26],[10,19],[11,26,19,27,4],[11,27,4],[17,27,4],[17,4],[10,9],[12,9],[6,5,0],[8,17,2,1],[8,2,1,8],[8,1,8],[5,8,5],[8,8],[8,1],[27,22,3],[3,3,1],[4,17,2],[27],[33],[34,34],[35],[36],[37],[38]]
  let blocks : List (List (ℕ×List ℕ)) := ([356332881337624267,545213937256082537,240621663633632454,971268646960390808,593414033579206850,555483875472634592,1083397185530079922,20581782839915027,18777692563804030,56081064259702898,37018638260178951,93441567253901904,74729149156722497,18788800683942040,149482508293133245,241018140600067532,1382199302157267751,39712647032973183,18804524533841952,39650210926882237,1520463221116955424,168181701368573976,1592106641144815653,149482211665593639,182011426105212663,204640507094384628,74037239959349432,94450599587053333,761290649229959018,502844051008902786,1980147740062738591,107]:List ℕ).map (fun v=>(List.range (if v=107 then 1 else 9)).map (fun j=>let i:=v/108^j%108; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p10 Good step) [3,2,5,7,13,127,31,11,47,17,233,23,71,101,27835215584741669,285664021767812969,15648209643140278899,71993038798087678871,643329694702854085339,3297660733646126353685,6805916880919620338902,406849717361746282724969] blocks step
  · decide +kernel
  · intro k h
    change k<32 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p8 : ¬∃s∈(let p : Array (List ℕ) := #[[],[31,127],[31],[3,7,13,103,383,823,1531,8191,48991],[31,127,131071],[31,127,253951],[31,127,524287],[3,7,13,103,383,823,1531,8191,131071],[3,7,13,103,383,823,1531,8191,195967],[3,7,13,103,383,823,1531,8191,262111],[3,7,13,103,383,823,1531,8191,524287],[3,7,13,103,383,823,8191],[3,7,13,103,383,1531],[3,7,13,103,617],[3,7,13,103,823],[3,7,13,103],[31,991],[3,7,13,127],[3,7,13,191],[3,7,13,311],[3,7,13,383],[3,7,23],[3,7,31],[3,7,41],[3,7,47],[3,7,83],[3,7,127],[3,11],[3,23],[7]]; ([(3,4),(3,5),(3,6),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,16),(17,2),(18,2),(19,2),(20,2),(21,0),(22,0),(23,0),(24,0),(25,0),(26,0),(27,0),(28,0),(29,0)]:List (ℕ×ℕ)).map (fun v=>((p[v.1]!.getLastD 2,p[v.1]!.toFinset),(p[v.2]!.getLastD 2,p[v.2]!.toFinset)))),Good s := by
  intro live
  let b : Array ℕ := #[4294967293,50166780,1605337020,4294967292,549685559292,520093693,1099373215740,532572798973,33554364,16252861,51370784700,2147466685,258013705,64503805,4294955004,70368188366845,65011453,130022893,4128211705,33554365,17042329567165,4294955005,16252801,32505721,137437904893,532575944701,17042396704765,8522825725,134216701,67108333,17454609240061,4789710033494017,1073733613,2064106105,17592186044417,22018173739009,520091581,4160732605]
  let p : Array ℕ := #[25083391,1685503,2147483647,1048573,4194271,2096893,524287,33554167,16777183,67108351,33292033,25685392351,8126431,536866807,32251903,4261412863,8126401,1048447,253951,507901,802668511,2147477503,16252801,260046847,262111,129006853,8522758417,266286399487,528412073983,32505727,16252861,524221,1073733343,4160741383,131071,32505793,65011447]
  let table : Array (List ℕ) := #[[2],[0],[3,0],[1],[4],[7],[11],[5],[6],[0,13],[3,8,0],[18,22],[1,1,5],[14,1,0],[20],[0,7],[6,20,2],[10,2],[5,14,7],[1,5],[8],[12,6],[19,3],[12],[8,3,1],[10],[15],[4,21,11],[16,12],[23],[1,1],[0,10,9],[6,11],[21],[26],[0,9],[13],[13,18,4,16],[9,3],[9],[1,24,6,17,1],[22,18,6,4],[1,31,6,1],[1,6,1],[9,19,4],[28,4,10],[29],[0,7,25],[4,20,21,2],[7,25,32,2,15,26],[14],[10,21,2],[15,2,15,27,28],[4,2,11],[15,15,27,28],[4,11],[30,15,26,27,28],[31],[4,2],[7,25,32,15,26],[16,19,4,12],[0,12,29,7],[17,30,10],[32],[17],[0,19,4,12,29,10,9],[1,31,1],[22,3,4],[13,4,16],[21,7],[19],[5,3,4,16,8,14,35,10,9],[33,14,10,9,23],[24,9,2],[24],[25,23,2,33],[25,33],[0,23,13],[34,2],[35],[27,2],[27],[0,23],[1,17,3,1,8],[8,3,1,5],[8,5],[5,18,4,16,14,10,9],[9,19,6],[1,34,24,6,17,1],[1,34,24,17,1],[16,3,12,8],[3,5,0],[17,30],[17,30,8],[0,8],[36,36],[37],[0,29]]
  let blocks : List (List (ℕ×List ℕ)) := ([392519637528270810,47161837305245395,478696862106505704,47498905105394749,8859346181137093,199567633537693,127640265955579856,549958697094012961,214180742530684114,94858216593708,94197560841817779,17017032324383425,70854254448151162,8595417108964456,681392637900592821,109417346938571473,52364097526558893,52363944737195945,1864002530929,59648513087862170,756226836950692933,103935210655373573,326710104662634229,17045327525740707,17188876244219722,347900]:List ℕ).map (fun v=>(List.range (if v=347900 then 3 else 9)).map (fun j=>let i:=v/98^j%98; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p9 Good step) [3,2,5,7,13,31,17,11,233,29,47,23,19,73,20091527829356579777077,732975846789438887584609,194260810336662690605053139,1035027759309923950199733707,1444644082218974086326257894,2255393868844908257218904915,5210766548152814577291644711,175700972409491506616474362242155679] blocks step
  · decide +kernel
  · intro k h
    change k<26 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p7 : ¬∃s∈([([3,7,13,103,383,823,1531,3061,8191],[31,127,3967,7933]),([3,7,13,103,383,823,1531,3061],[31,127,7873]),([3,7,13,103,383,823,1531,3061],[31,127,8191]),([3,7,13,103,383,823,1531,8191],[31,127]),([3,7,13,103,383,823,8191],[31,127]),([3,7,13,103,383,1531],[31,127]),([3,7,13,103,617],[31,127]),([3,7,13,103,823],[31,127]),([3,7,13,103],[31,991]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967292,4294967293,50166780,129005581,33554364,134216700,1605337020,3371004,1073733612,67096572,2147466684,1048573,67096573,262140,507901,133144765,644915964,17592186036224,130022893,32499901,8388540,2147466685,16252861,524220,257917693,2097144,4294955005,125965,64503805,520093693,33554365,52587579572220,66571730941,524221,2096892,97980,1048572,17177755644,16246765,262141,17592186044416,20109992157184,67108332,4294955004,66584065,2097145,65011453,1064952660733,17592135712765,4294410240]
  let p : Array ℕ := #[1685503,4194271,131071,524287,33548287,33554167,1048573,25083391,16777183,67108351,6121,536866807,16381,63487,322457983,64502791,66572383,253951,2147483647,262111,1048447,2096893,1015423,128958847,16249951,8126431,32505727,48991,991,3967,7873,524221,63463,8191,62983,8126401,32251903,16252801,507901,2147477503,4261412863,17042530303,33285865471,16252861,195967]
  let table : Array (List ℕ) := #[[1],[3],[2],[8],[10],[0],[4],[5],[4,6,0],[12],[17],[9],[11],[0,11],[14],[21],[13],[6,9],[2,1],[6,5],[6],[25],[9,0,1],[5,1,4],[0,4,5],[0,5],[11,2],[1,4,15,16],[1,15],[0,14,11],[1,5],[16,10,2,0],[30,6],[22],[18],[35],[0,7,5],[2,0],[7],[23,12,2],[7,2,3],[24,32,3,22],[7,3],[24,22,6,8],[26,23],[26],[1,23],[38],[9,0],[23],[27,33],[13,10],[27,12],[11,34,2],[14,12,13,2],[19,13,2,17,3],[7,10,2,3],[39],[20,3,0],[0,6,0,1,8,9,14],[3,4],[8,14],[40,18],[41],[5,1],[42],[16,10,3,0],[28,17,1,35,24],[16,0],[43],[15,24,36,4,5],[1,4,5],[29,5],[29],[15],[12,37],[44],[22,38,3],[12,3],[45],[46,6,25,8],[31,18],[32,25,26,4,16,39,40,41],[31],[47,42],[48],[32],[18,43,8,4],[15,8,4],[1,4,16],[18,4],[15,26,4],[15,4],[19,6],[19],[33,2],[33],[34,12,27,2,44,19,3],[14,28,29,30,13,2],[13,27],[36,2],[36],[28,28,29,30,13,2,17,3],[34,2,19,3],[20,19,3,20,0],[3,3],[2,31,0,1],[0,0,1,7,9],[4,20,6,0,1],[0,6,0,21,1,8,7,9],[0,7,9],[37,18],[37],[49,0,1,7,9],[5,1,8,7],[0,8,7,5],[5,7],[2,0,21,1],[2,21,1],[20],[7,31,3],[2,3,0],[7,20,6],[7,6]]
  let blocks : List (List (ℕ×List ℕ)) := ([1351930482490318999,1408279333331942281,468347920870391672,1477352914488975268,529863363619749756,1509166816474101353,3471459691574035777,3751520779692321787,1708911868708904392,313768535327825811,1768826859127540805,4643834877998902957,2630118595872,5296057622992033842,5634260885214150015,5764462827419160637,175351924363378916,6141252499017523771,6210213253868425805,175351925725020444,1126481039064714347,120336320924620004,2072167020569319258,6930108657033590282,4750]:List ℕ).map (fun v=>(List.range (if v=4750 then 2 else 9)).map (fun j=>let i:=v/124^j%124; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p8 Good step) [3,2,5,7,13,31,11,47,19,233,17,37,89,113,59,31179655499400898163653,223156435247647926442717,772277716174537788918447,4481645990102645207635585,38071175807411004341925893,9459598228123415969610354998,33564739920591790245343559897,1771926148263960927708210879149] blocks step
  · decide +kernel
  · intro k h
    change k<25 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p6 : ¬∃s∈([([3,7,13,103],[31,127]),([3,7,13,103],[31,991]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4159667965,4294967292,133144765,519958525,1048573,1604448252,4294967293,2147466685,32243773,1039925245,32497645,137437904892,12534732,32497405,33554364,100277244,134216700,4294955005,262141,253885,1048572,3371004,64487545,67096573,32761,262140,524221,200556540,4062205,274825478461,3133692,67108332,126973,157380,126925,32760,48960,66584065,34085060605,137437904893,401111484,1566972,9884,26364,125965,16380,196092,97980,24480,195852,130545519730689,70368744177665,545459286013,1073733612,2147466684,4294955004]
  let p : Array ℕ := #[33548287,1685503,131071,8191,1048573,33554167,524287,16777183,4194271,2031103,66572383,126943,16381,16248703,783421,16121887,4294148101,823,7933,63463,12241,67108351,2147483647,4261412863,32243773,6267367,991,3967,7873,1531,6121,24481,391711,1566847,16248823,8522760703,191,383,617,7927,13183,3061,97927,50138623,33292033,200555743,1604445943,2079833983,2147477503,4127170561]
  let table : Array (List ℕ) := #[[0],[1],[3],[7],[10],[4],[11],[5],[24],[0,0,10],[29],[6,5],[9],[17],[4,2],[15],[14],[2,0],[22],[16,8],[31],[12],[32,26,27,28,3],[19,18,3],[25,30,3],[20],[15,1],[13,4],[13],[2,4,13,7,0],[39,16],[6,0,5],[9,5],[22,7],[23],[27],[8,4,9],[21,6,14],[14,14,4,1],[12,4,1],[12,1],[5,1],[21],[40],[30,4],[30],[26],[42,36,37,38,17],[43,17,3],[18,39,3],[18,3],[33,40,12],[25,12],[25],[33],[34,3],[18,12,19],[4,19,2],[18],[19,12],[19],[44,3],[45,17,29],[46,29,3],[47,41,3],[48,3],[35,20],[36,12],[36],[35],[20,3,20,2],[34],[18,3,19],[49,31],[20,2],[20,20,2],[26,12,11,2],[27,31,42,2,32,6,33,1],[4,11,2],[28,11,2,6],[13,2,6],[21,6],[14,4,1],[15,2,1],[2,7,0],[8,6,9,8],[37,4,9,8,15,7],[1,43],[38,8,34,7,44,0,10,21,22,23,16,35],[38,23,16,35],[50],[51],[2,15,7,0,5],[6,7,24,0,5],[6,24,0,5],[2,0,5],[9,10],[2],[37],[10,8],[8],[28,4],[28],[28,11,6],[16,32,6,33,1,8],[13,6],[16,14,1,8],[1,1,8,25,21],[23,13],[2,13,0],[3,13,0,10],[1,21,45],[11,46,22],[11,22],[52,47,48,49,23],[53],[0,7,0,10],[3,0,10],[5,5],[16,1,8],[2,6,13,0],[1,5],[54],[27,5],[8,9],[8,11,2,6,9],[55,25],[5,14,1],[2,9,15,0],[1,1,25],[2,34,0],[17,24,0],[17,0],[23,4,9,15,7],[8,11,2,9],[1,1],[23,11,2,6,9,15],[26,2],[41,6],[41],[19,18]]
  let blocks : List (List (ℕ×List ℕ)) := ([8180314846084921175,786782394379547342,10068745202735968303,3620332247142078868,3911297653915060789,12585638514064676409,4561790074572686307,314801259920296089,157346633344744870,14071486796133071713,1753575773460107562,472089677034851751,5013278128673600816,15889646495345232402,5432183673405812496,123063162468556870,6695393650211509,10884518655297872,1224338993396210268,18905544991239360466,630311758473711647,1139174543132548529,3329378591216027542,20453298653796426416,1889223586384861967,20938964268474248734,158410056447842255,21868659384074212921,140]:List ℕ).map (fun v=>(List.range (if v=140 then 1 else 9)).map (fun j=>let i:=v/141^j%141; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p7 Good step) [3,2,7,5,11,31,233,13,47,17,113,19,397,53,46081440874027039,39273792730261162222,9203677231666806940603,73537457828749825888135,593412679123307113172541,56565326510508423130911031,147476542099612981530517603,974301251458883013624270103] blocks step
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p5 : ¬∃s∈(let p : Array (List ℕ) := #[[31,61],[],[31],[3,7,13,103],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,391711,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,391711,783421],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,391711,1685503],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,524221],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,1566847],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,1685503],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,391711],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,1048447],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,262111],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,391711],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,16381],[3,7,13,103,127,383,823,1531,3061,6121,12241],[3,7,13,103,127,383,823,1531,3061,8191],[3,7,13,103,127,383,823,1531,8191],[3,7,13,103,127,383,1531],[3,7,13,103,127,617],[3,7,13,103,127,761],[3,7,13,103,127,823],[3,7,13,103,127,1523],[3,7,13,103,191],[3,7,13,103,383],[31,127],[31,991],[3,7,13,127],[3,7,13,191],[3,7,13,311],[3,7,13,383],[3,7,23],[3,7,31],[3,7,41],[3,7,47],[3,7,83],[3,7,127],[3,11],[3,23],[7]]; ([(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(21,0),(22,0),(23,0),(24,0),(25,0),(26,0),(27,0),(3,28),(3,29),(30,2),(31,2),(32,2),(33,2),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1)]:List (ℕ×ℕ)).map (fun v=>((p[v.1]!.getLastD 2,p[v.1]!.toFinset),(p[v.2]!.getLastD 2,p[v.2]!.toFinset)))),Good s := by
  intro live
  let b : Array ℕ := #[8388540,67108332,33554364,66584064,12534732,6218424,3371004,2147466684,1604448252,33535104630781,134216700,67070209294333,4294967293,428118012,401111484,549685559292,3133692,6520490196732,1753570353084,4294967292,511705021,17592135712764,2096892,262140,16380,4093640701,1073733612,17454609240060,4294955004,4193784,1048572,12180,1644,63963133,31981561,8522825724,2046820081,17045521404,137437904892,4260868284,545459286012,31178868932609,59753588072449,140719503179772,2704307526697980,2097144,1566840,195852,32760,12240,4932,9872]
  let p : Array ℕ := #[1685503,4194271,6267367,2096893,1048573,1566847,783421,2147483647,33554167,524287,3109213,274842779647,33292033,16777183,1048447,487,1951,31231,499711,7995391,15990781,4261412863,31981567,2147477503,8522758417,25470664831,27399536767,101882659327,67108351,214059007,1073733343,2130434143,524221,255852511,511705021,200555743,2046820351,272729643007,391711,131071,24481,16381,3061,823,1523]
  let table : Array (List ℕ) := #[[0],[1],[2],[7],[8],[1,2],[3],[4],[0,0],[5],[6],[11],[2,1],[9],[0,3],[3,1,2],[9,7],[15],[0,0,3],[20,20],[12],[14],[3,0,1],[10,1],[4,1],[25,15,16,17,18,19,22],[2,2],[19],[26],[13],[10,1,12],[17,11],[17],[18,11],[18],[3,10,1],[3,1],[0,4,0,3],[5,3],[16],[6,6,4],[4,0],[22],[23],[31],[32],[2,6,4,0,1],[3,4,0,1,2,13],[33,15,16,17,18,19],[3,0,1,2],[34],[2,1,2],[19,1,2,13,12,28],[35,12,28,7],[12,20,33],[12,34],[36],[37,21],[38],[13,2,13,8],[14,13,8],[14,8],[7,35,29],[7,29],[13,8],[10,13,12],[10,12],[8,8],[4,0,1],[5,9,5,0],[2,4,5,0,10,1],[3,5,0,10,1],[39,8],[11,15,16,17,18,19,22,36,7],[40,30,31,23,7,21,24,25,26,27],[41,7],[21,23],[15,21,24,25,26,27],[27,30,31,23,21,24,25,26,27,37,11],[42],[21,11],[21],[43,11],[44],[27],[28],[28,8],[2,0,1],[2,10,1],[5,4,5,0],[0,5,0,10],[0,10],[6,9,6,14],[0,6,14,4,0],[0,14,4,0],[4,0,3,1],[3,3,1,2],[4,3,1],[3,3,1],[0,14,0],[29,0],[5,14,4,5,0],[29,4,5,0],[5,5,0,3],[5,5,0],[16,38,32,9],[6,32,9,6],[6,9,6],[4,4,0],[13,0],[6,4],[16,9],[16,4],[45],[46,9],[22,6],[30,39],[30],[47,40],[23,41],[48],[24,42],[49],[50],[24,43],[24],[51,44]]
  let blocks : List (List (ℕ×List ℕ)) := ([346575239886801228,106550304335212,1296568407888068933,3887561112095425833,4296836006454367716,1456623423360117481,272850067347129525,4602990468584280377,4842532458388358866,204637017968536442,5219576111775230085,1089803595833386258,5287870918755980753,5524370563244196816,248950688552879648,5956495175770905997,609110741774128657,80078267949461758,4266013917938972,346775261371892168,406605757809390976,486545104332732379,87270565068733513,6699848454168050282,6835260704400655123,614032434110398505,4699684895274497,2764475328400286301,7465632920171544316,7775359043912601929,2973631651461646685,3001689686747409403,5760]:List ℕ).map (fun v=>(List.range (if v=5760 then 2 else 9)).map (fun j=>let i:=v/127^j%127; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p6 Good step) [3,2,5,7,17,19,13,11,47,71,31,113,41,29,165492386452448372963246,9417520606181709764566758743,53159486923719700603201128193,203738805470492771084443087367,994934873223408215123234262137,6214840505795278322255642251855,7225646480607874660137163532751,188460802131676959908682801377819] blocks step
  · decide +kernel
  · intro k h
    change k<33 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p4 : ¬∃s∈(let p : Array (List ℕ) := #[[31,61],[],[31],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,97927,131071],[3,7,13,103],[31,61,7995391],[31,61,31981567],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,97927,262111],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,97927,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,97927,1048447],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,262111],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,391711],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,16381],[3,7,13,103,127,383,823,1531,3061,6121,12241],[3,7,13,103,127,383,823,1531,3061,8191],[3,7,13,103,127,383,823,1531,8191],[3,7,13,103,127,383,1531],[3,7,13,103,127,617],[3,7,13,103,127,761],[3,7,13,103,127,823],[3,7,13,103,127,1523],[3,7,13,103,191],[3,7,13,103,383],[31,127],[31,991],[3,7,13,127],[3,7,13,191],[3,7,13,311],[3,7,13,383],[3,7,23],[3,7,31],[3,7,41],[3,7,47],[3,7,83],[3,7,127],[3,11],[3,23],[7]]; ([(3,5),(3,6),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(21,0),(22,0),(23,0),(24,0),(4,25),(4,26),(27,2),(28,2),(29,2),(30,2),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1)]:List (ℕ×ℕ)).map (fun v=>((p[v.1]!.getLastD 2,p[v.1]!.toFinset),(p[v.2]!.getLastD 2,p[v.2]!.toFinset)))),Good s := by
  intro live
  let b : Array ℕ := #[4294967293,100277244,33554364,82528175100,4260868284,549685559292,66584064,4294967292,428118012,1023410041,401111484,1604448252,67108332,102684688380,17592186036225,1073733612,65498242621,410735607804,137437904892,2046820081,8388540,511705021,523985941501,4093640701,2097144,1566840,127926013,134216700,31981561,438389490540,4294410240,1125899906842625,3371004,549684510972,17045521404,27611926524,18754222448641,70368744177665,103486894080001,205341559464,202213970239489,3570760708808705,3133692,6218424,4093632445,17592186044417,28949275598849,26411294736385,78653170753537]
  let p : Array ℕ := #[1685503,2147483647,4194271,214059007,1048573,6267367,524287,33292033,16777183,802224127,4261412863,15990781,67108351,33554167,50138623,536866807,511705021,1048447,2096893,783421,255852511,262111,13805963263,1023410041,41264087551,524221,487,1951,31231,499711,7995391,31981567,2130434143,391711,2579025223,2147205121,8522760703,27396208351,68718952447,131071,1566847,63963007,127926013]
  let table : Array (List ℕ) := #[[0],[9],[1],[2],[5],[7],[3],[14],[4],[10],[11],[12],[1,0],[19],[5,1],[21,11],[0,11,20],[3,10],[18],[24],[25],[26],[8],[6],[28],[20],[15,3],[15],[22,23,1],[16,1],[16],[17],[2,4,0],[10,13],[27,7],[4,3,15,9],[4,9],[29],[13],[6,2,5],[12,5],[8,21,6,17,0,2,7,14,12],[7,14],[30,12,3],[7,15],[30],[3,21,6,17,0,2,7,14,12,3,35,1,10,36,22,37],[0,16],[22],[31,16,1],[3,1,10],[17,24],[33],[31,16],[34,10],[35],[18,22,24],[17,38],[3,22],[1,25,6,0],[1,6,0],[23,26,27,28,39,29,30,31],[32,4],[8,4,0,8,14],[36,1],[37],[4,3],[38,16,1],[3,4,0,8,14,3,32,1,10],[0,23],[3,1],[39,4,0,8,14,3,32,10,24],[40],[41],[2,17,4,0],[2,4,0,18],[1,0,18],[1,18],[2,18],[32],[42,21,33,6,17],[43,33,25,6,40,0],[20,25,6,19,0],[6,6,19,0,2],[23,26,27,28,29,30,31],[2,19,4,0,2],[6,4,0,2,5,8],[4,2,5,8,7,12],[0,41],[44,42],[4,15],[8,5,8,13],[10,8,13],[8,13],[6,8],[6,0,2],[27,2,7],[11,13],[2,2],[11,19,4,0,2,8,7,12,3],[11,7,12,3],[45,1],[46],[7,15,9],[7,9],[47,16,1],[13,9,1,34],[29,1],[13,34],[48],[13,15,9,1],[13,9,1],[6,0,2,5],[23,26,27,28,29,6,30,31],[4,2,5,7,12],[8,5,13],[6,2]]
  let blocks : List (List (ℕ×List ℕ)) := ([188177880677576884,48990084402979555,997315342447657546,598763575305863516,641512892728100535,685638902735852656,105975330645901879,2354345053766521702,2467096924417367882,247920721722427578,73912685166146860,2739540636424517565,2903908693033087509,3061489429873397450,307938008852037039,3307427286199330177,389288898912642685,4563957958406126,144928912016385798,3753679518888928556,1261732554248203585,1275538474056549917,885433051799569502,4009988692411352508,1193294458247443242,28479727477548]:List ℕ).map (fun v=>(List.range (if v=28479727477548 then 7 else 9)).map (fun j=>let i:=v/117^j%117; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p5 Good step) [3,2,5,7,19,31,17,11,13,113,47,233,29,71,347476181043533699791679,35924818505935839927946079,83074887116766976024199881,7955091437616227236686929515,15925569542610049549257607142,35166842029571671609072112903,12540313730014531270174775978489,60628178913917081518937155076313] blocks step
  · decide +kernel
  · intro k h
    change k<26 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p3 : ¬∃s∈([([3,7,13,103,127,191],[31,61,31231]),([3,7,13,103,127,191],[31,61,131071]),([3,7,13,103,127,383],[31,61]),([3,7,13,103,127,617],[31,61]),([3,7,13,103,127,761],[31,61]),([3,7,13,103,127,823],[31,61]),([3,7,13,103,127,1523],[31,61]),([3,7,13,103,191],[31,61]),([3,7,13,103,383],[31,61]),([3,7,13,103],[31,127]),([3,7,13,103],[31,991]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[25068540,4294967293,4294967292,2147466684,67108332,66584064,428118012,100277244,401096700,410735607804,33554365,127926013,1048573,4294955005,262140,8522825724,108003324,8388541,134216701,134216700,1604386812,137437904892,17177755644,67108333,999421,3371004,4093632445,1099373215740,8521777212,16380,48960,4260868284,4093640701,524220,32749059325,8383759249405,15990781,511705021,198713340,2147466685,12419544,33554364,97980,2096892,262141,1048572,1048440,32904124194817,70368744177665,407526727740,134140150153213,63963133,17045521404,153996033720321,54799073532,2046816445,69285781725184,274844090364,70368188366844,39766733258752,17045516832,38757062246400]
  let p : Array ℕ := #[4194271,524287,1685503,50138623,2147483647,1048573,33554167,33292033,2096893,12534271,214059007,131071,262111,16777183,1048447,4261412863,63963007,8191,524221,127926013,536866807,487,1951,31231,7995391,31981567,67108351,4260888607,823,388111,1531,12241,16381,200548351,13183,26161,78691,210943,776221,3104887,3061,6121,24481,97927,391711,499711,2046816223,15990781,532610821,17043546271,68718952447,8522760703,1073733343,8588877823]
  let table : Array (List ℕ) := #[[0],[4],[2],[1],[3],[6],[2,6,3],[5,0],[12],[13],[1,1],[11],[3,3],[7],[9],[18,0],[23],[8],[1,16],[26,19],[21],[17,1],[10,5,0],[10],[16],[10,5],[24],[30],[14],[25,11,12,1,14],[8,9,6],[20,33,10],[3,10],[20],[19,7],[0,0],[0,5,2],[0,2],[0,8],[33],[11,1],[7,0,7],[27],[15],[5,2,8,0],[7,8,0,7],[6,6,3],[6,3],[22],[1,11,1],[16,28,17,34,35,36,37,29,1],[17,5],[17],[18,1,0],[38,29],[13,6],[39],[16,1,38,39],[40],[41,5],[29,28,30],[29,30],[42,40,17],[14,41,17],[14,17,31],[14,31,32],[43,32,42,43,11,12,44,1],[44,21,22,23],[12,11],[24,21,22,23,11],[0,12,1,14,2,0],[19,18,2,0,9,7],[19,2,8,0,9,7],[0,8,0],[5,0,9],[4,9],[2,6],[5],[0,18,1,2],[0,1,2],[8,2,9],[1,11],[8,9,13],[31,13],[31],[0,14,5,2],[0,5,2,8],[0,2,8],[25],[32,21,22,23,45,1,24,25],[45,12],[46],[5,12,1,14,2,0],[1,5,13,16],[5,18,2,0],[2,18,2,0,7,3,26,10],[2,3],[34,4],[34],[15,26,10,4],[15,10,20,4],[27,20,4],[47,19,46,4],[35,4],[35],[48],[15,4],[49,15],[50,16,4],[2,10,20],[9,20,4],[9,4],[5,12,14,2,0],[36,5],[36],[51,5,24,13],[37,47,13],[1,13],[52,0,7,3,26,48,4,15],[21,4,49],[53],[9,50],[54,15,51],[37],[32,25],[55,5,24,13,25],[28,52,4],[22,4,27,15],[22,27,15],[56],[57,53],[58],[59],[60,27,15],[61],[28,4],[28]]
  let blocks : List (List (ℕ×List ℕ)) := ([6499428635856370983,7088229991823582343,3234865073538178872,3411773879885129015,3537396766454514857,3731153259910017841,387707679357819269,31769969375545179,279212282006408953,9874394481099478424,2186306794475687940,10874982805314864315,244638778983985,11500036532140878015,251898803479400175,2444939350990512715,12784577754331164312,346311259797404619,250100789587144065,905218140180273142,5874317537683547394,14250262739463321479,479960243964183798,2592567612961544117,1494622751399957380,16250434722572203192,377744323564124165,1617837555004168705,2591082]:List ℕ).map (fun v=>(List.range (if v=2591082 then 4 else 9)).map (fun j=>let i:=v/137^j%137; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p4 Good step) [3,2,5,7,13,19,17,11,31,47,233,71,113,41,20207316921087767254525746597,388747726406323091339713314157,1063924167662654325785425788653,6128211111372152649737624892179,15454703969426745417310376025157,42506978874190898085090092625502,165595193312108932857873292151705,2456300197503213488269548521299781] blocks step
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p2 : ¬∃s∈([([3,7,13,103],[31]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967293,1073733612,134216700,67108332,4294955004,274875744252,4294967292,137437904892,33554364,397425660,4093640701,511705021,33535104630781,2578383612,8388540,12419544,262140,794850300,16767550225405,66584064,130980511741,6696960,127926013,20143620,8522825724,1048572,1552440,2147466684,4093632445,31981561,8383775113213,113241107673600,4398012891132,157380,104640,15990781,794851320,65498242621,1640664598524,3281345624580,545459286012,6209772,7933,1232,9884,999421,16380,32760,52320,16381,32761,255852025,63963133,2046820081,26787852,40287240,6408878172,14155097967612,17592135712764,22704372834305,654909438204,8186281981,82582460022785,281474976710657,422873620127745,188814926299137,857211324,198712572]
  let p : Array ℕ := #[4194271,2147483647,67108351,1048447,15990781,16381,7995391,31231,499711,31981567,262111,1048573,33554167,6209773,99356287,16777183,4261412863,524287,3204439087,3104887,2147477503,2096893,63963007,776221,255852511,10071811,4093140991,823,131071,536866807,13393927,99356671,8191,13183,26161,127926013,33292033,16374560767,2558239993,127,191,383,388111,397425151,198712831,511705021,3348481,137437872127,877784465407,272729643007,40287241,1289191807,61,991,617,761,1523,487,1951,78691,524221,1714422271,1023410041,820332299263,20143621,2046820351,428605663,52321]
  let table : Array (List ℕ) := #[[0],[1],[3],[11,4],[2],[5],[4],[13],[15],[14],[7],[8],[6],[18],[19],[12],[9],[2,0],[10,5,7,10,8,3,6,9],[23],[12,1],[20,26],[16],[17,14],[3,13],[0,21,22],[28,35],[9,12],[0,3,22],[29],[34],[26],[17,0,2,14],[5,1],[2,19,0],[2,0,13],[22,3],[3,15],[27],[4,2],[6,2],[0,4,24],[1,44],[36],[0,45],[10,5,7,10,8,17,3,6,9],[7,1],[7,18],[30,4,24,1,37],[24],[5,16],[31],[32],[25],[42,52,39,53],[43,39,40,41],[44,40,41,54,55,27,56],[45,57,58,32,7,28],[46,27],[16,32],[47],[48,27,32,33],[49],[33,33,5,34],[16,5],[33,34],[16,27,33,34,59],[50],[21,28,42,17],[21,42,17],[2,17,23,19,0],[35,5,7,10,8,3],[14,23,11,19],[8,11,0],[10,8,60,6,9],[4,12,14,43],[5,20,1],[15,0],[2,23,11,19,0,15],[2,11,0,15],[22,21],[22],[51],[17,2,14],[4,12],[4,29],[2,0,13,15],[8,13],[6,15,2],[6,29],[9,15,12],[52,21,6],[10,6,9],[9,23,11,19,0,15,2],[9,2],[53],[35,5,7,10,8,17,3],[10,21,6,9],[6,12,14,43],[6,0,13,2],[6,13,12],[54,11,46,0,25],[4,46,0,25,30,36,2,31],[7,0,2,61,20,1,18],[7,20,1,18],[3,25,30],[55],[5,25,30,12,31,20,1,18,16],[27,31],[0,62],[37,1],[37],[24,1],[38,1,16,47],[39,48],[39],[30,4,24,37],[56],[24,18],[38,18,16,47,49],[57,49,48],[58],[31,63],[13,64,36,2],[4,36,50,2],[4,50],[20,5,7,10,8,3,6,9,65,1,26],[40,29,51,20,1,38,16],[59,1],[32,38,16],[60],[40,29,51,20,38,16],[61],[62],[63],[64],[65],[66,2],[1,66],[1,31],[8,0],[8,25,30],[26,17],[41,23,11],[8,11],[67],[41],[21,11],[21],[25,67,28],[25,28]]
  let blocks : List (List (ℕ×List ℕ)) := ([16867326640229917722,18227228794365383379,8780514819088515517,1411374168363171570,9520825181187344071,21417565148601782710,312439986126739464,7096322361756923864,23273128900154396385,7034805571758927448,7458697688484607338,863102505559437523,25755969074993991062,4610994555747564554,175449952964500603,12339993177455340380,27033499230738072619,1088331646999650815,27749641677281010292,814624678052793386,2721267730914514530,5169561972405565229,810887077314935164,29926539789392773059,3715980009640107363,3727246599202790424,1437919104890641181,3809216729139087047,272533817758229288,1904580382002519517,34327493715733176860,4081252627629958872,5914223269887290910,518927537173978975,3225499736255804133,40266457047689403137,11621190877]:List ℕ).map (fun v=>(List.range (if v=11621190877 then 5 else 9)).map (fun j=>let i:=v/151^j%151; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p3 Good step) [3,2,5,7,19,13,17,31,11,47,233,23,71,29,444811511635931968783774820561,161773272696531976708881595236355,320013530904108119419765552076369,641446869240609965740852228425106,413222517924424568744489500042829803,12004781279450379407273880076130224331,16229781103320542813816489971472448537,32558513898748551955071931623326705321] blocks step
  · decide +kernel
  · intro k h
    change k<37 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p1 : ¬∃s∈([([3,7,13,47,103],[31,61,127,8191,16381]),([3,7,13,47,103],[31,61,127,8191,31231]),([3,7,13,47,103],[31,61,127,8191,131071]),([3,7,13,47,103],[31,61,127,15493]),([3,7,13,47,103],[31,61,127,31231]),([3,7,13,47,103],[31,61,487]),([3,7,13,47,127],[31,61]),([3,7,13,47,751],[31,61]),([3,7,13,47,1663],[31,61]),([3,7,13,47],[31,127]),([3,7,13,103],[31]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))),Good s := by
  intro live
  let b : Array ℕ := #[4294967292,4294967293,98418684,8388540,33554364,16365092605,262141,262140,2147466685,1048572,108003324,549685559292,67108333,67096573,33554365,63951421,2097144,127852285,1048573,15990781,133144765,8388541,1073733613,134216701,4193784,62461,4294955004,31981561,639337020,511705021,2096893,2097145,16381,12012,19991292,1249452,619644,1048441,524221,3901,998845,817257511354369,17592186036225,70368744177665,79195369439233,217946124,4294955005,1703724,134216700,67108332,2096892,16380,1981]
  let p : Array ℕ := #[1048573,524287,3405823,131071,4194271,16777183,63926143,2147483647,49209343,31231,624727,67108351,54493183,524221,33554167,770047,33548287,499711,7995391,262111,8191,16381,1048447,487,499423,536866807,2096893,108973063,210943,15990781,6007,127,1951,1073733343,751,823,13183,309823,1663,15607,8182546303,9995647,27257983,851863]
  let table : Array (List ℕ) := #[[0],[2],[12],[3],[10],[8],[9],[1],[5],[4,0],[6],[2,2],[5,7],[1,11],[22],[7],[14,0],[13],[26],[27],[16],[0,8],[11],[8,6],[4],[25],[6,9],[18,3],[13,1],[4,15,0],[0,15],[20,16],[29],[0,1],[15,9,3,17,18],[21,1],[31],[32],[33],[2,13,2],[17],[0,12],[11,7],[5,25,7],[17,14],[23,4],[14],[1,14],[2,26,2],[0,12,27],[7,21],[3,10,0],[3,0],[24,0],[24],[16,10],[10,34,35,36,3,28,37,1,15],[18],[19,9,17,1],[36,28],[19,0],[19],[19,9,3,17,1],[0,1,15],[15,0,18,5],[15,18],[20,29,5,16],[20,5,16],[15],[15,9,3,17,1,18],[13,29],[18,3,19],[30,19,1],[21,13,1],[30],[37],[38],[39,23],[7,38,30,20],[25,31,23,32,20],[7,30,20],[9,20,3],[6,39],[1,3,24,1],[2,21,19,1,22,2],[40],[21,24,1],[1,1,4,6,11],[1,0,4,5,6,11],[1,5,14,6],[1,14,6],[41,6,33,7],[1,33],[11,8,7],[11,8],[42],[28,2,8,12],[1,6,11],[2,13,1,2],[1,25],[23,0,4,5],[28,13,2,8,12],[1,5,14],[23,24,4],[4,22,0,2],[4,0,26,2],[1,4,6,11],[43,40],[44],[2,2,5],[0,5,8],[45,22,0,2,5,8,12],[28,8,12,27],[17,1],[46],[9,3],[6,21,9],[7,20],[9,21,3,19],[6,31,23,32,9],[14,0,4],[2,10,41,42,16],[0,16],[47,19,1,10],[3,13,1,10],[3,1,10],[4,0,4],[48,4],[49],[34,4],[34],[3,10,43,22,0],[3,22,0],[50],[35,13,1],[35,1],[51],[52]]
  let blocks : List (List (ℕ×List ℕ)) := ([845832617761487702,3874531090281048400,4006973553082482501,4238632122126015119,2267628705802611164,534735819196076226,9342732706333247191,1388283686939078958,10559076209750301016,11612627198161290849,1666226491492504649,679637119385957462,2933898125987673439,12891223848881971758,1064381091418809422,13460844914931444218,13561269189982575677,1714847714725897418,2867778255703787215,369028371120250356,18065468636,131677993812296785,15173927956064971051,2087229467903906694,16049174000440406217,16622559755713990542,444512521328842375,444183521315030589,7253730453779271557,50044039604]:List ℕ).map (fun v=>(List.range (if v=50044039604 then 5 else 9)).map (fun j=>let i:=v/138^j%138; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p2 Good step) [3,2,5,7,17,11,31,137,13,47,19,233,41,37,23,73533726933542799421,2885059649189653435805,20240136198342770235427,266065051543002598289674,562770492931886855185787,588202808264732159553639,2934991702521442606465601,6705058430220824493040289] blocks step
  · decide +kernel
  · intro k h
    change k<30 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem shared8p0 : ¬∃s∈([((2,∅),(2,∅))]:List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))),Good s := by
  intro live
  let b : Array ℕ := #[4294967293,4294967292,262140,67108332,33554365,108003324,4294955005,4294955004,2030450605,2147466684,33554364,16380,134216700,16381,1981,67096573,3901,31165,3966205,253,32760,1073733612,60,973,7933,15853,262141,32761,134216701,1073733613,3154092540,332,2460,155952,3564,1224,3324,26364,524221,421884,8388540,1540092]
  let p : Array ℕ := #[1983103,4194271,1048573,2096893,524287,770047,16381,127,16777183,54001663,8191,1048447,487,13183,131071,524221,33554167,751,823,210943,309823,67108351,262111,23,13,31,61,223,307,7,11,47,43,1231,3583,1951,991,103,15493,31231,33548287,79314943,3,41,83,1777,613,191,311,383,1663,6007,2478403]
  let table : Array (List ℕ) := #[[0],[1],[3],[7],[2],[6],[5,1],[13],[4],[9],[11],[9,9],[10,2],[14,26,7],[16,12],[20],[14],[2,13,6],[2,6],[15],[12,1],[0,15,0],[8,0],[1,16,9],[0,0,3],[0,3],[10,5,2],[5],[19,25],[23,7],[17,10],[17],[24,36],[25],[2,10],[27],[29],[0,15,4,0],[12,5,1],[6,0],[0,0],[3,8],[21],[4,2,0,3],[6,0,3],[6,3],[4,3],[4,11,2,0],[8,6,14,22,11,0],[22,42,29],[22,29,30,23],[31,30,24,23,25,43,31,44,7],[32,24,32,7,27,28],[19],[11,27,28,33,45,34],[13,12,35],[33,46,10],[34],[35],[11,24,32,27,28,33,34],[36,23,31,37,7,47,48,49],[11,37,7,17,50],[16,7,12],[26,12,35,10,38,39],[11,17,18],[37,18,51,10],[2,10,13],[2,17,18,10,13],[38,38,6,39,14],[5,17,18,13,14,19,20,4,5],[26,6],[18,14,4],[15,4,0,1],[1,5,52],[4,2,0,1],[28,1,8,40],[0,40,21],[0,21],[28],[15,8],[15,1],[18,2],[18],[8,6,22,4,11,0],[39],[40,19,20,4,5],[0,4,0],[0,2,0,8],[1,16],[4,2,0],[0,8],[12,4,1],[12,5,2,1,8,9],[10,2,1],[7,16,9],[10],[30,9,21,41],[30,21],[21,41],[12],[5,19,20,5,1],[18,11,2],[0,2,0,3,8],[8,11,2,0,8],[8],[5,19,20,4,5,1],[1,4,5],[41],[1,5,2,8],[8,6,14,22,4,11,0],[1,4]]
  let blocks : List (List (ℕ×List ℕ)) := ([328756162417790149,347239652308796329,372159239858558263,1388554872369871307,1464845304653943688,93045938833725649,175256546655628630,821040980660945446,38619707382768962,1843874712752414032,1989744687921748036,46109075015629496,18689840190724092,452674078616622,71026836710571209,2193670852193502848,2281780223313604058,116349885309829071,1046258321637958378,1084803403901095604,138496904785503606,258285916222186376,574684905297209115,11680,281948212417612633,581117230625679102,23254897524579057,69764650237302754,459101568762]:List ℕ).map (fun v=>(List.range (if v=459101568762 then 6 else 9)).map (fun j=>let i:=v/111^j%111; let r:=table[i]!; (b[r.headD 0]!,r.tail.map (fun i=>p[i]!))))
  apply shared_segments (e:=4) (t:=5/8) (eps:=1/10^20) (rad:=1/10^15) Good live (shared8p1 Good step) [3,2,5,7,11,13,31,47,17,233,19,29,71,23,263,50786234965,9791582670571,18967699237371,213874970850511,307629181763986,334079227987897,3630688192483957,9926419356723319] blocks step
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
theorem universal8 : ¬Good ((2,∅),(2,∅)) := by
  intro h
  exact shared8p0 Good step ⟨_,by decide,h⟩
end

set_option maxHeartbeats 3000000 in
theorem grid8 {p k : ℕ} (pp : p.Prime) (p3 : 3≤p) (cap : p<10^17) (kb : k≤56)
    (dy : 2^k≤p ∧ p<2^(k+1))
    (charge : 5*p^2<2^(2*k+4) ∧ 2^(2*k+4)<10*p^2 ∧ 2^(2*k+4)≤10*p*2^k)
    (outside : p∉([7,13,53,103,107,109,431,827,853,1721,1723,1733,3413,3467,6607,6823,6949,13109,13219,13759,27277,27283,54547,55009,55147,55469,109141,109147,109159,209717,209719,209743,211369,218227,220057,419483,443609,838969,845623,872747,872749,873083,873121,1677727,1677941,1690933,1691141,1691243,1745479,1745489,1745501,1760233,1760309,1760449,1774433,3355453,3355853,3355873,3382277,3382297,3382517,3490957,3491651,3492287,3492487,3520483,3520607,3520901,3548851,3548863,3549101,6710887,6711713,6712129,6764981,6765019,6981967,6982009,6985009,7040933,7041817,13421917,13423451,13424231,13527457,13963853,13963909,14081861,14083621,14195417,26843623,26848513,27054913,27927919,27927983,28163777,28180183,53694107,53697079,54116663,55855531,55855951,55866413,56327441,107387701,107393851,108240527,111711059,112655329,112668649,112668859,112720967,112721149,223506343,225309803,225337267,225442303,429551623,429576233,446927293,450620491,450674591,859150801,901240981,901242631,1731834941,1731844799,1787709169,1802478311,1802698361,3436403357,3463690423,3575418337,3604956629,6872825969,7149577403,13745612603,13746412397,13746412807,28610672347,57196619267,115372695029] : List ℕ)) (Good : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))→Prop)
    (off : ∀s,Good s→p∉s.1.2 ∧ p∉s.2.2)
    (step :
      let mass (P : Finset ℕ) : ℚ := ∏q∈P,(1+1/(q:ℚ))
      let available (P : Finset ℕ) := P.filter (fun q=>∀r∈P,¬q∣r+1)
      let oddIndex (B : ℕ) := 2*((Nat.log 2 B-1)/2)+1
      let upperBound (P : Finset ℕ) (B : ℕ) : ℚ :=
        mass P*((((B:ℚ)+1)/((B:ℚ)-1))^(available P).card*(4*(2:ℚ)^oddIndex B/(4*(2:ℚ)^oddIndex B-3)))
      let advance (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)) :=
        if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
        else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))
      let classified (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
        let B:=r.1/2
        let left:=r.1%2=0
        let side:=if left then s.1 else s.2
        let other:=if left then s.2 else s.1
        side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
          ∀I∈(available side.2).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
            side.1<q → q≤B → q∉insert 5 other.2 → q∉r.2.toFinset → ¬q.Prime
      let fits (p u : ℕ) (t eps : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Prop :=
        if r.1%2=0 then
          ((mass s.2.2-eps)/t)*u≤p ∧ (p:ℚ)≤1+(upperBound s.1.2 (r.1/2)+eps)*u
        else
          (mass s.1.2-eps)*u≤p ∧ (p:ℚ)≤1+((upperBound s.2.2 (r.1/2)+eps)/t)*u
      ∀s r,classified s r→Good s→fits p (2^k) (5/8:ℚ) (1/100000000000000000000:ℚ) s r ∨ ∃z∈advance s r,Good z) :
    ¬Good ((2,∅),(2,∅)) := by
  apply universal8 Good
  intro mass available oddIndex upperBound advance shapeOK separated fits covered W s r sh _ cover good
  rcases step s r (shape_sound (W:=W) (s:=s) (r:=r) sh) good with hit|next
  · exact (outside (cover p k pp p3 cap kb dy charge (off s good).1 (off s good).2 hit)).elim
  · exact next

set_option maxHeartbeats 3000000 in
theorem ratio8 {L R : Finset ℕ} {C D i j : ℕ} (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (low : ((5/8:ℚ)-(1/1000000000000000:ℚ))*(∏q∈L,(1+1/(q:ℚ)))≤∏q∈R,(1+1/(q:ℚ))) (high : (∏q∈R,(1+1/(q:ℚ)))≤((5/8:ℚ)+(1/1000000000000000:ℚ))*(∏q∈L,(1+1/(q:ℚ)))) : False := by
  have empty (S : Finset ℕ) (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠5) : S.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    obtain ⟨mem,lt⟩:=mem_filter.mp h
    have t:=(pr q mem).1.two_le
    have n:=(pr q mem).2.1
    omega
  apply universal8 (fun s=>L.filter (fun q=>q ≤ s.1.1)=s.1.2 ∧ R.filter (fun q=>q ≤ s.2.1)=s.2.2) _ ⟨empty L lp,empty R rp⟩
  intro mass available oddIndex upperBound advance shapeOK separated fits covered W s r sh sep _ good
  exact ratio_step (W:=W) (s:=s) (r:=r) (t:=5/8) (rad:=1/10^15) (by norm_num) dis lp rp leq req low high sh sep good
end OMA.GaussianWideProject

/- The residual factor of a prime charge is trivial or the prime itself.
This avoids refactoring the fixed numerical prime in every checked prefix. -/
namespace OMA.PrimeGridCases
open Finset
private theorem prime_rem {p : ℕ} (pp : p.Prime) (v : ℕ) :
    (p/p.gcd v).primeFactorsList=if p/p.gcd v=1 then [] else [p] := by
  have dv:=Nat.div_dvd_of_dvd (Nat.gcd_dvd_left p v)
  rcases pp.eq_one_or_self_of_dvd _ dv with e|e
  · simp [e]
  · simp [e,pp.ne_one,Nat.primeFactorsList_prime pp]

private theorem prepare {p : ℕ} {Q : Finset ℕ} (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p) :
    (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣p) ∧ (∀q∈Q,q∉({5,p}:Finset ℕ)) ∧ Q.filter (·≤2)=∅ := by
  refine ⟨fun q h=>⟨(ord q h).1,(ord q h).2.1,(ord q h).2.2.2⟩,?_,?_⟩
  · intro q h mem
    obtain z|z:=Finset.mem_insert.mp mem
    · exact (ord q h).2.2.1 z
    · exact (ord q h).2.2.2 (Finset.mem_singleton.mp z ▸ dvd_refl _)
  · apply Finset.filter_eq_empty_iff.mpr
    intro q mem le
    have prime:=(ord q mem).1.two_le
    have n2:=(ord q mem).2.1
    omega

/- Each row is one natural. Its low three bits encode the number of children.
The following fields index the children in the prime table. The remaining high
bits give the cutoff. Each row in this table has at most seven children. -/
theorem check_fields {d C t : ℕ} {Q Wits : Finset ℕ} {x : ℚ}
    (dp : d.Prime) (ordinary : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q))
    (near : |(∏q∈Q,(1+1/(q:ℚ)))-x|≤1/100000000000000000000)
    (primes : Array ℕ) (width : ℕ) (packed : List (List ℕ)) :
    let decode (x : ℕ) : ℕ×List ℕ :=
      let n := x%8
      let y := x/8
      (y/2^(width*n), (List.range n).map (fun j=>primes[(y/2^(width*j))%2^width]!))
    let chunks := packed.map (fun b=>b.map decode)
    let F : Finset ℕ := {5,d}
    let lo := x-1/100000000000000000000
    let hi := x+1/100000000000000000000
    let start : ℕ := 2
    let P₀ : Finset ℕ := ∅
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        let reject := decide (∃v∈Wits,1<q.gcd v ∧ q.gcd v<q)
        decide (b<q → q≤B → q∉F → ¬q∣d → q∉row.2 → reject=false →
          hi<ab P*(1+1/(q:ℚ)))
      let exps (I : Finset ℕ) (δ : ℕ) : Bool :=
        let base := δ*(∏r∈I,r)
        let lo := Nat.log 2 ((b+1)/base)
        let high := Nat.log 2 ((B+1)/base)
        if B+1<base then true else (List.range (high+1-lo)).all (fun k=>test I δ (lo+k))
      let ds := (if rem=1 then [] else [d]).foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1}
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈ds,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^((if rem=1 then [] else [d]).length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    let raw (s : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) :=
      match s with
      | []=>[]
      | (_,P)::rest=>row.2.map (fun q=>(q,insert q P)) ++ rest
    let jump (s : List (ℕ×Finset ℕ)) (chunk : List (ℕ×List ℕ)) := chunk.foldl raw s
    let init := [(start,P₀)]
    (chunks.foldl jump init=[] ∧
    (∀i∈List.range chunks.length,
      (chunks[i]!).foldlM step ((chunks.take i).foldl jump init)=some ((chunks.take (i+1)).foldl jump init))) →
    False := by
  intro decode chunks
  obtain ⟨ord,off,initial⟩:=prepare ordinary
  have lower : x-1/100000000000000000000≤(∏q∈Q,(1+1/(q:ℚ))) := by linarith only [(abs_le.mp near).1]
  have upper : (∏q∈Q,(1+1/(q:ℚ)))≤x+1/100000000000000000000 := by linarith only [(abs_le.mp near).2]
  have core:=OMA.MultiPrimePrefix.gcd_blocks (Wits:=Wits) dp.pos ord flat off lower upper initial chunks
  dsimp only at core ⊢
  simp_rw [prime_rem dp] at core
  intro cert
  exact core cert.1 (fun i hi=>cert.2 i (List.mem_range.mpr hi))

end OMA.PrimeGridCases
namespace OMA.PrimeGridCases
open Finset
section
variable {p C D i j : ℕ} {L R : Finset ℕ}
variable (pp : p.Prime)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p)
    (left : C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q)) (right : D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q))
    (wl : |(∏q∈L,(1+1/(q:ℚ)))-((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000)
    (wr : |(∏q∈R,(1+1/(q:ℚ)))-(5/4:ℚ)*((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000)
include pp ord left right wl wr
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch4_0 (mem : p∈([5,17]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[7,13,19,31,37,61,67,79,103,127,139,151,157,223,271,277,313,433,487,541,607,631,823,991,1063,1087,1213,1663,1777,1783,1951,3967,7927,7933,8191,15607,16381,19423,63463,126943,131071,155383,262111,524221,524287,1015423,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8662657,14154247,16248703,16248823,16777183,17325313,33554167,67108351,116916223,233803903,259979263,536866807,554410111,636452863,1073733343,1108813087,2079833983,2147477503,2147483647,4159668223,5091590143]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,31,71,89,4233723448168536515,310258318949799677149,982295677400247293330542,81982361475662457803123481}:Finset ℕ)) pp lp left wl qs 7 [[17409,1023805451,6980509755,268463274,4199641,8388881,91072,16384,937137,10128,7752,2148667419,323308346688621,58203987107],[2195359994,575698274571,16112064810,6945688953139,2029468001,3735643513,51644040,94000165194,222185698658,337388027242,3530921337,5260949913,46838504,27292320],[16777216,141734624618,1239275897,10945080,9645496,536871265,6129424,134218049,1502688,281475652949284,0x9407e58a13b,1540856161,2284663161,22673264],[235545215330,42562343846267,416489325954,24912176,29231408,19207880,22653184,14154248,7087992,930507522220348,0x41a482c54a544,0xa86e0ae58a94c,89015938627939,643897192799643],[0x40000003d76e5bc,6831842334143963,0x24749c76a3c5890df5,0x14eeb5049498f161c,1982121446448,0xb6272e35d263a,3806226210048,287656048064,28969181190729,327358765872,115367880432,0xb3ffcc708f1623,426695127277098,3952161111609],[45169536720,36836174576,3518041237049,36997990200,31927032432,327424197598762,2907176945209,31406869400,27138087352,2777462166073,28293392648,25229038008,4294967296,3175640360],[0xb62ffadbf7cf5dc,0x3db438044486fdf4,510700657384986,0x16c8376f493223b,0x4000000012642,0x96218934249,96516322368,77729382080,7341662121545,66756942792,55602624112,748679123248706,6604860171849,57690717384],[50408263392,0xeea55fea8f121b,97456431465438755,8796093022777,99977174472,8796093022793,68719476736,51353129608,4887184504377,58909633088,5663090616905,47964144936,281474976783906,2199023256121],[21123295840,20563247240,16346551320,537666009593,4294967296,377436645881,3435847512,3483181624,200752586217,1823135376,1164213576,48931714505,501251256,379350544],[1099511680402,14177388953,21163300281,189432904,83268072,48593152,290930995546,3941991777,0xbf065f6acd7b,0x810ac447af1bb,57950294439394,0x15c3db20428301ec,0xb59463d90a02,2042726589969],[0x823c488f8f1a2b,313869020765746,2703303983673,27451737688,24639482208,2444713260601,24557660328,22282536832,15221326528,0x6230f6df0a0a,6267184160,7386084664,5469127120,6460264200],[4294967296,166540845545,1471702640,1198025600,2184163024298,16934463929,2413223799242,21177330129,187874160,164805160,18658362825,160274080,94887408,605433941370],[7473382809,67108864,40686736,274877955442,288107841914,2727264657,23828920,19267848,17584336,12711016,124220125522,226664690010,2160677217,5435085177],[67108864,2700674425,28189176,200602205554,1835080057,2147484049,16777216,14336264,94792626522,894889313,1413026169,12712168,1118582137,9755184],[6168264,0xa16a358a94b,19307746341203,0xfa7103160b15c,41532893872483,0x2af06ab362c17c,0x4000003466c584,11616625049,15923496369,139756376,12875735449,17163621825,146701520,10169862561],[74978272,67108864,6534985113,60216912,7493556633,67108864,50693560,18420976,22553264,49836508496251,509666444674,31735144,4737592729,40759096],[23024624,27062080,14852616,16777216,29685327117683,34543321137531,35184378692995,2147484049,16777216,2252571025,19284056,17548520,15200352,2147484049],[16777216,269864453506,15200024,16777216,14154248,10341816,115891548506,1089095009,1639503225,1878532481,14154248,1306880377,11362472,7262984],[68719522130,83861877082,773119329,1178544505,10342584,7549824,5551144,68719522138,536871265,5289480,4697056,134218049,1469512,1283752],[389064,4295005474,33603881,332816,262144,137443442923,1807780098,19889425,33554721,329112,26174753,254032,8388881,85616],[73256,5256441,52360,1464481,2097361,22432,227567802,2097361,17616,16384,1500353,10144,8504,67122250],[2097377,16384,5608,31994970,342121,3552,2392,2148670507,2819892283,4363792459,8592307299,10051928171,117983362,1437841],[2097385,16384,9360,806033,7880,5664,537745,4856,4096,46940266,63850626,524433,4184,4096],[3528,2576,37631058,297081,2808,2736,1128,156745,33305698,41697386,395393,3648,2912,2368],[186449,1304]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,37,1221,1810,4277,16031}:Finset ℕ)) pp lp left wl qs 7 [[56345,2920421419,8592308299,30453942387,1073776882,12669201,2889388314,27412769,262144,212016,73120,2610377,33448,2097393],[16384,549009,756889,8976,4096,500809,1293497,12824,405617,4096]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch4_1 (mem : p∈([19,37,79,149,257,293,631,1171]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[7,13,31,37,61,127,151,157,223,313,433,487,607,631,991,1063,1171,1213,1663,1777,1783,2341,3583,3967,7927,7933,8191,16381,19423,28663,63463,126943,131071,155383,262111,524221,524287,1015423,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8662657,14154247,16248703,16248823,16777183,17325313,33554167,67108351,116916223,233803903,259979263,536866807,554410111,636452863,1073733343,1108813087,2079833983,2147477503,2147483647,4159668223,5091590143]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,31,37,71,89,5377973028754627465,1538089113091560101611,2211700601239162186449558,5782053740576992115033641}:Finset ℕ)) pp lp left wl qs 7 [[28673,2148142099,323288867285061,58202798179,2195351738,575697086667,16112056546,6945687896307,2029467937,3735643449,51644040,94000156938,222185690402,337388018986],[3530921273,5260949849,46838504,27292320,16777216,141734616362,1239275833,10945080,9645496,536871201,6129424,134217985,1502688,281475517673692],[0x9407e4880fb,1540856097,2284663097,22673264,235545207074,42562342789435,416489317698,24912176,29231408,19207880,22653184,14154248,7087992,930507386945788],[0x41a4824448504,0xa86e0a648890c,89015937571107,643897191742811,0x40000003566c57c,6831842333087131,0x24749c769fbd78edb5,0x14eeb5049417ef5dc,1982121446464,0xb6272e35d05fa,3806226210112,287656048064,28969181190665,327358765872],[115367880432,0xb3ffcc707ef5e3,426695127268842,3952161111545,45169536720,36836174576,3518041236985,36997990200,31927032432,327424197590506,2907176945145,31406869400,27138087352,2777462166009],[28293392648,25229038008,4294967296,3175640360,0xb62ffadb76cd59c,0x3db438043c76ddb4,510700657376730,0x16c8376f48301fb,0x4000000010602,0x96218934209,96516322368,77729382080,7341662121481,66756942792],[55602624112,748679123240450,6604860171785,57690717384,50408263392,0xeea55fea7ef1db,97456431464381923,8796093022713,99977174472,8796093022729,68719476736,51353129608,4887184504313,58909633088],[5663090616841,47964144936,281474976775650,2199023256057,21123295840,20563247240,16346551320,537666009529,4294967296,377436645817,3435847512,3483181624,200752586153,1823135376],[1164213576,48931714441,501251256,379350544,1099511672146,14177388889,21163300217,189432904,83268072,48593152,290930987290,3941991713,0xbf065f5aad3b,0x810ac446ad17b],[57950294431138,0x15c3db203a72e1ac,0xb59463d8e9c2,2042726589905,0x823c488f7ef9eb,313869020757490,2703303983609,27451737688,24639482208,2444713260537,24557660328,22282536832,15221326528,0x6230f6dee9ca],[6267184160,7386084664,5469127120,6460264200,4294967296,166540845481,1471702640,1198025600,2184163016042,16934463865,2413223790986,21177330065,187874160,164805160],[18658362761,160274080,94887408,605433933114,7473382745,67108864,40686736,274877947186,288107833658,2727264593,23828920,19267848,17584336,12711016],[124220117266,226664681754,2160677153,5435085113,67108864,2700674361,28189176,200602197298,1835079993,2147483985,16777216,14336264,94792618266,894889249],[1413026105,12712168,1118582073,9755184,6168264,0xa16a348890b,19307745284371,0xfa7102950911c,41532892815651,0x2af06aab52a13c,0x4000002c56a544,11616624985,15923496305,139756376],[12875735385,17163621761,146701520,10169862497,74978272,67108864,6534985049,60216912,7493556569,67108864,50693560,18420976,22553264,49836507439419],[509666436418,31735144,4737592665,40759096,23024624,27062080,14852616,16777216,29685326060851,34543320080699,35184377636163,2147483985,16777216,2252570961],[19284056,17548520,15200352,2147483985,16777216,269864445250,15200024,16777216,14154248,10341816,115891540250,1089094945,1639503161,1878532417],[14154248,1306880313,11362472,7262984,68719513874,83861868826,773119265,1178544441,10342584,7549824,5551144,68719513882,536871201,5289480],[4697056,134217985,1469512,1283752,389064,4294996186,33603809,332816,262144,137442386083,1807771842,19889361,33554649,329112],[26174681,254032,8388817,85616,73256,5256377,52360,1464417,2097289,22432,227558514,2097289,17616,16384],[1500281,10144,8504,67117098,2097305,16384,5608,31989810,342081,3552,2392]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,23,55,69}:Finset ℕ)) pp lp left wl qs 7 [[4196354,67117098,2097305,16384,5608,360]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,23,33,65,161}:Finset ℕ)) pp lp left wl qs 7 [[18433,9963530,268453994,4199569,8388817,91072,16384,20059170,4363131947,8591384635,10051003459,117976138,1437785,2097313],[16384,9360,805977,7880,5664,537689,4856,4096,46933058,63843402,524377,4184,4096,3528],[2576,33300538,41690178,395337,3648,2912,2368]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,33}:Finset ℕ)) pp lp left wl qs 7 [[4196354,41951274,677953,10432,3984,336]] (by decide +kernel)
  · exact check_fields (Wits:=({1,2,3,7}:Finset ℕ)) pp lp left wl qs 7 [[6584]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,26,61,181,1309,12489,13115}:Finset ℕ)) pp lp left wl qs 7 [[4196354,477780098,137442384043,33554641,134217985,1342864,17098961,4294997210,49114345,532096,317352,121056,39104,408]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,14,23,39,253}:Finset ℕ)) pp lp left wl qs 7 [[19457,10225674,4199569,8388817,91072,20845602,36577322,67120194,600153,5520,4096,2816,273473,2512]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,26,61,181,305,1771,9231}:Finset ℕ)) pp lp left wl qs 7 [[4196354,137442384043,33554641,134217985,1342864,17098961,4294997210,49114345,532096,317352,121056,408]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch4_2 (mem : p∈([1181,1229,1231,1283,2341,2441,2459,2521,4703,4721]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[7,13,31,61,103,127,223,433,487,853,991,1777,1783,1951,3583,3967,4723,6823,7927,8191,13183,15583,15607,16381,26161,27271,28663,39343,52321,54583,80671,131071,161341,249727,262111,314623,524221,524287,645367,851863,873343,1048447,1048573,1994623,2096893,4194271,13631383,33554167,109051903,1744615423,2147477503,2147483647]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,22,23,69,85,91}:Finset ℕ)) pp lp left wl qs 6 [[1049602,17173546,13917232219,268445314,5062297,10874553,216744,97128,268445314,4464793,113072,82296,4194457,75736],[10088,368]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,23,23989,31161,37829,357790}:Finset ℕ)) pp lp left wl qs 6 [[12289,4196882,68734355996,17180499051,37042726515,97302424731,43989398012668,70368822936844,1228781307667,1582545684763,32529337122,627006761,981715281,16777216],[752385873,13310504,451332905,651066193,11316536,541587793,9238984,368649513,8012560,6332624,1215309203739,23276505890,420701993,598667601],[10312464,7888000,333582633,7142224,6254568,286147369,6005424,5009408,12847204114,246901529,17179888418,268435753,5760432,5064752],[3715224,198893337,3674864,3014496,47081681,67109113,1604088,508304,1073753778,18432185,397064,284128,174144,5360793],[9082553,164128,87672,2126843443,67115090,1166433,21688,16384,8592,9296,4264,3552,1368]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,19,23,307,11186,22011,1561895,31061953}:Finset ℕ)) pp lp left wl qs 6 [[12289,4196882,62291905052,5713072707,460596850,68720339611,177721913003,5530631890,1099512857851,2286100466451,61153397538,72437487402,9618951952211,236506864474],[4298090345,80601032,67108864,2905064297,51158872,40372520,19889232,86920386386,1720917337,31282160,23865648,54116177226,973329233,68719499610],[1073742177,17603944,16777216,15207984,9732704,20183960354,369669929,558171473,9733384,7219960,5370728,2011592,5188435666,261937401],[416278825,591218001,10171176,1865000,67109113,1158544,20169937,408784,264328,860106410,16777401,262144,16777417,231800],[31016,28392,27561522,812113,1014881,16384,6656,4096,3464,1304]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,10,11,13,17,157,181,221,5181,333221}:Finset ℕ)) pp lp left wl qs 6 [[8193,1934346,10979874,305193,791062682,85977738915,34337465,67109113,1180296,30546113,32043745,625344,305904,262144],[5624,4196890,80937,135729,2488,1384]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,6,7,11,13,23,55,61,91,1403}:Finset ℕ)) pp lp left wl qs 6 [[1049602,16777369,67109113,1342864,416]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,22,23,115,119,741}:Finset ℕ)) pp lp left wl qs 6 [[13313,4196882,1430490155,522673558588,526776,250649690,268445330,4861593,125528,100632,268445330,4474521,100832,87000],[2059385,38720,2307193,42016,710737,926817,16384,4936,1704]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,23,41,83,1599,2534,5405,33781}:Finset ℕ)) pp lp left wl qs 6 [[12289,4196882,68734355996,12786801227,1073751690,316272523995,379405609,56325494082,1073742161,19474568,16777216,249665785,631436585,1073742161],[20799760,2540480,4294983386,120089849,228170513,17179888418,268435753,5474592,4842456,1475720,268445298,6572697,759148210,14563513],[16777425,262144,225136,102504,4194457,74616,31591986,67115090,1048673,19064,16384,8008,4120,3464],[1352]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,29,31,47,223,59080037469035,146882029265486,1415725043581407,163047926750424499}:Finset ℕ)) pp lp left wl qs 6 [[9729,2622474,16777369,7935311602,0xeca37140fb,7599537628824837,281475063991060,707539524970,20568891257,377953232,161539608,667716918006588,274877930322,18806043497],[0x2b0def2b39e58b,281474976737170,6742589497753,385906555336,131690912304,4398046511513,111886127720,68719476736,73902728,17592187541843,883584884074,25665743737,471461440,215131280],[6040346985,131316944,73657432,4294967657,73649664,45154904,17495568,1382075745,25736272,3209461713699,68719496490,131843478834,274877930322,1099511651690],[4145399128442,77566449025,1407509672,1073741824,268435456,82844208,3342701417,61858456,22509712,74592048434,1800624977,2709308777,48444888,23260648],[16777216,0xab14ad54cf34,3754473902907,928409937,16777216,68719499602,1077631841,18716672,16777216,16777216,687093073,12780384,828284241,15302864],[12941696,34984776506,7595904,9786976,6814904,18771102482,29525986082,646570281,1073742161,21599104,862049617,16777216,478134585,6814904],[17179888418,280567593,453002033,546687313,9787840,374081329,6808520,238875921,17179888418,268435753,5793560,5090352,5376538,9669674],[16781362,328769,6152,4304,3024,142385,2632]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,17,43,47,103,233,515,658,731,9087}:Finset ℕ)) pp lp left wl qs 6 [[1049602,641585,16777369,4294983354,67108864,1316528,392]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,85,101,181,299,606,1267}:Finset ℕ)) pp lp left wl qs 6 [[1049602,18713642,23146896475,643768,11611801,1241461946,27286225,555424,363080,9716921,177536,12608,376]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch4_3 (mem : p∈([9439,9833,18731,39019,39023,75503,75511,78049]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,7,11,13,23,31,43,47,61,127,223,367,433,487,733,991,1777,1783,3583,3967,5503,7873,7927,7933,8191,13873,16381,28447,28663,56893,74923,75511,131071,157327,262111,455167,524221,524287,599383,624391,629311,699007,917503,1048447,1048573,1248781,1397761,1820671,1834993,2013457,2029567,2096893,3640327,4194271,4832767,9989887]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,43,15566,48477,128639,2520065}:Finset ℕ)) pp lp left wl qs 6 [[1051146,19600458,870559890,385684094691,1073742121,219437722978,8044600753,211751792,64797248,158497537,268435753,5658968,2560448,1520252626],[36771033,2578824938,52366585,67109121,1164528,761936,349640,922761,16384,376]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,43,173,6574,27727,136345,139191}:Finset ℕ)) pp rp right wr qs 6 [[262658,90343443,5214770,311369,1089122466,12296438530,1326139591435,650672425,68719500642,1136039281,16880056,16777216,476552513,559269217],[9754752,5785496,268435753,5325744,4294983890,1099512857347,0x6caf85344b0c,67211645738,97309448522,1961473377,3090655145,56410072,31096072,16777216],[2698992046915,50835118410,812115297,14950896,14156264,648630113,11527560,11468864,530984265,7793592,6530008,327555369,483136841,6981704],[4718768,1176744,2776,39977,5214786,142409,16783962,265321,4784,4096,2136,3149882,4198978,71753],[1816,1248,65609,1144,12313,16425,344]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,29,65,77,87,181,362}:Finset ℕ)) pp lp left wl qs 6 [[1051146,520761490,3172252898,5554553074,199796481,28442086698,52374001970,1073742177,18518200,15796400,9152968,3006016,67109121,1279712],[16777425,349720,416]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,6,7,11,13,73,83,143,415,511}:Finset ℕ)) pp rp right wr qs 6 [[262658,6323079188,7639602,941936,4096,47145,6591042,14456394,25762394,35167338,757873,15832,10504,7880],[262249,4096,2912,3608634,4198978,87625,2352,1472,65609,1328,496,12825,16425,360]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,439,67054426,722335103,1924064571,13195112995}:Finset ℕ)) pp lp left wl qs 6 [[13833,4198954,1583748171,888024932476,0x837acb0b2485,67177735466,125294732642,3597581713,70018216,40012416,16777216,68720406707,1887910082,617805332707],[303510007958292,374389337994,10819362233,229819568,103207504,0x919ec38d95b,0xea97e19e363,28741541291915,13511638969,268435456,15410286521,268435456,123792792,4294967705],[5983313337,105874448,70986424,3935533449,67108864,39639688,94475970442,1378318233,25652920,26742432,16777216,233471761,17179888418,268435753],[4874368,4500720,2655152,615568,2292758738,62532833,79805185,1698304,740504,278128,11728577,1107670738,21807321,320584],[262144,927478986,14565073,262144,16777433,248920,119016,268447898,293777594,5655233,9725137,177704,116952,80072],[17180666523,275132602,4954305,113520,96296,62984,73888,268447930,4194497,81320,72088,883321,1048713,16384],[5672,1752]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,61,109,233,5002,8393,15249,22135}:Finset ℕ)) pp lp left wl qs 6 [[1051146,19960906,1121433282,274878969555,1228403820291,3478828436251,1069078825,1708448609,2505878953,44326848,310099156916564,1497094497,30473536,92735529338],[21674696,21649544,17224240,17208360,16199528,268435753,6699184,6808280,5576278250,11119445250,18276010770,24898652962,475126569,762641249],[13889280,593891681,10433744,6432800,3461624,148251921,2687544,1274272,262144,974985,16384,376]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,34,91,181,759,905}:Finset ℕ)) pp lp left wl qs 6 [[1051146,19633226,924790930,158497537,268435753,5658968,1646704338,41732313,48764137,67109121,1164528,386968,928393,16384],[376]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,233,782,61503,225533,29310235}:Finset ℕ)) pp lp left wl qs 6 [[13833,4198954,1575359563,860644515964,0x79a4cb0b2485,82863361,2173632,68720406707,1478604994,289731000531,1341704620803,49145204522,4398048139579,5275771263843],[99481936746,120387430794,28968248,29122616,23330680,1504521097,22494816,18940776,1153715593,16794040,16777216,960067433,1073742217,16107656],[447710009,7919736,5702488,8739112194,205716241,3685040,2375248,1482536,449416,1806809298,42555105,936464,546184,262144],[10565825,1073755858,18739417,268824,262144,836482250,12813521,247464,15482585,227576,110984,268447898,277819578,5281473],[8912081,160568,109280,76400,17180666523,268447930,4734145,107648,92040,62984,71352,4114617,4194497,78264],[874105,1048713,16384,5632,1752]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch4_4 (mem : p∈([80671,149839,157327,161323,314597,314651,599359,604073,604249,624271]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,7,11,13,23,31,43,47,61,127,223,367,433,487,733,991,1777,1783,1951,3583,8191,15607,16381,28447,28663,56893,131071,161341,249727,262111,499423,524221,524287,645367,851863,1048447,1048573,2096893,4194271,4833991,7337983,13631383,16777183,33548287,33554167,109051903,1744615423,2147477503,2147483647]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,29,31,47,223,1766473171705,32533098848422,932066376637193,1036213993790859}:Finset ℕ)) pp lp left wl qs 6 [[9737,2624026,17460897,0xeca36eb6d3,7599536947083997,281475051241708,707539522354,20568891233,377953232,161539608,667716903126804,274877926690,18806043441,0x2b0def2b385f73],[281474976735610,6742589497729,385906555336,131690912304,4398046511489,111886127720,68719476736,73902728,17592187308835,883584881458,25665743713,471461440,215131280,6040346929],[131316944,73657432,4294967601,73649664,45154904,17495568,1382075689,25736272,3209461547259,68719493890,131843475722,274877926690,1099511649074,4145399126882],[77566449001,1407509672,1073741824,268435456,82844208,3342701361,61858456,22509712,74592045322,1800624929,2709308721,48444888,23260648,16777216],[0xab14ac91c50c,3754473703187,928409889,16777216,68719495970,1077631785,18716672,16777216,16777216,687093025,12780384,828284193,15302864,12941696],[34984773394,7595904,9786976,6814904,18771099882,29525983482,646570241,1073742113,21599104,862049569,16777216,478134545,6814904,17179885818],[280567553,453001993,546687265,9787840,374081289,6808520,5378626,9671754,16783954,329321,6152,4304,3024,142417],[2640]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,33,43,181,313,1267,1565}:Finset ℕ)) pp lp left wl qs 6 [[1051146,683976858,754644225,1634565921,51851432,22223537,621840,416]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,149,111215,112189,158194,281163}:Finset ℕ)) pp lp left wl qs 6 [[12297,4198954,68744974916,17180534419,451946650,68720274083,163538807979,301290303667,15004743489,20102242649,367920584,12604783314,1201165843691,1537033125619],[28146712826,525976833,784982817,13967192,631156513,10932896,436243201,625074465,10816224,8179384,331241217,7085040,6172848,3768688],[1664752,4464948418,11003148498,17179885794,310637313,6586664,5167048,3229040,1566096,945312,19129025,381840,262144,837594282],[16456369,262144,254040,4596385,117144,77544,2101844051,67117690,1135753,21008,16384,8448,9168,4232],[3512,1360]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,21,23,115,143}:Finset ℕ)) pp lp left wl qs 6 [[9737,2624026,122715857,268435713,5592544,5411394,9737290,16783954,332393,6224,4336,3048,143441,2648]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,23,29,47,231522,265205,609427,716243}:Finset ℕ)) pp lp left wl qs 6 [[12297,4198954,68744974916,17180534419,49562691739,274878771371,100349952242,13645055809,307861024,818957636930,17179869521,334609104,245690864,119167185],[225681121,268435713,4839872,1206704,1307618474,30027953,849224,459000,252880,6304929,11216561,210440,99344,2150078547],[67117690,1196169,22336,16528,8728,9416,4296,3584,1368]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,23,47,149,292515566,1059426069,3331281305,53189906909}:Finset ℕ)) pp lp left wl qs 6 [[12297,4198954,68744974916,17180534419,462071962,68720274083,180292955307,5680248002,70368812284628,0x9a081c703cec,4398047575795,103030276346,4022517553,67108864],[274877926690,10455749425,17179869537,268435456,73683176,1563290881,274877926690,9004343601,216256664,68689504,1875811105,2646329137,46081040,55326033666],[77279316250,95107140386,1931603753,2272289585,38937952,26247024,23218872,16100080,65343605018,68719495970,1185394473,20398672,16961536,16777216],[11475744,1429155626739,26922598650,523158785,864570145,16101936,653928225,11634784,416612609,646112033,11476688,8136768,302240513,6870032],[5862056,2076792,5330580674,1099512690899,29918839010,736909057,1073742113,18605368,679273761,11864624,280983809,6314120,4797784,1925472],[67109073,1181600,20336321,413176,266304,863906986,16777393,262144,262144,4662945,119224,78448,2103941203,67117690],[1138825,21080,16384,8464,9184,4232,3520,1360]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,14,39,59,181,295,1991}:Finset ℕ)) pp lp left wl qs 6 [[1051146,666544282,17179885778,2642160433,51933176,8258960,21446833,583976,416]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,17,19,47,113,181,4794,37855,39767,61721}:Finset ℕ)) pp lp left wl qs 6 [[1051146,19698762,67013159067,16730235201,419588968,1951018674,55866041,4294980810,81364177,2124352,1341624,30964937,587992,227576],[938633,16384,376]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,17,23,31,47,59,71,2015,3009,3266,59549}:Finset ℕ)) pp lp left wl qs 6 [[1051146,18879562,26265396867,19786088658,584888930098,18642960225,355613128,268435456,651246369,12754304,982921378,1787932850,47864513,67109073],[1328360,572800,262144,11473585,216248,12944,376]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,6,7,11,13,65,1231,8617}:Finset ℕ)) pp rp right wr qs 6 [[262658,6323079188,7672370,796751105,1769611041,61357632,4096,47145,6623810,14521930,25893466,35429482,765553,16040],[10592,7928,262249,4096,2920,3641402,4198978,88137,2352,1472,65609,1328,496,12825],[16425,360]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch4_5 (mem : p∈([645367,1258597,1258601,2416399,2517197,4833397,4833991,5162221,5162923,9589693,9666779]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,7,11,13,23,31,43,47,61,127,223,367,487,1777,1783,3583,5503,8191,16381,28447,28663,56893,131071,262111,524221,524287,699007,851863,1048447,1048573,1397761,2096893,2795521,4194271,4832797,5591041,7337983,11184127,13631383,16777183,33292033,33548287,33554167,58701823,66572383,67108351,109051903,178913281,216479371,2147483647,4261412863,10310438911,11540610727]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,83,162197,4963255,102538761,244468034}:Finset ℕ)) pp lp left wl qs 6 [[9737,2624026,17694857,1099512458931,0x8254138db2bc,68719489730,1440621769,274877924074,1099511647498,4145399127378,77566449009,1407509672,1073741824,268435456],[82844208,1800624873,2709308681,48444888,3754473470171,928409833,16777216,68719492842,1077631737,18716672,16777216,16777216,7595904,9786976],[17387664066,326817481,546687209,9787840,6808520,4842928,5378626,9671754,16783442,329313,6160,4304,3024,142417],[2640]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,29,31,47,67,113,5394,8695,16159,38927}:Finset ℕ)) pp rp right wr qs 6 [[262658,90343443,5247538,312393,1235985026,268435456,75626161,1719240,2776,39977,5214786,142921,16783450,265825],[4792,4096,2136,3149882,4198978,71753,1816,1248,65609,1144,12313,16425,344]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,19,31,47,233,341498635,1272506482,8091665241,1540447267373}:Finset ℕ)) pp rp right wr qs 6 [[262658,90343443,5247538,312393,1211769474,68719492298,223660063978,131522440,4294967553,8367359257,16315831609,268435456,16777216,4571802770],[157943411914,0x36657cc594cf2c,4263536408,0x6a647afe17d94c,274877907329,4388830000,137461485953,1906421736,1431306248,1731834968,1073741824,881076792,96510536,1609328],[2776,39977,5214786,142409,16783450,265825,4784,4096,2136,3149882,4198978,71753,1816,1248],[65609,1144,12313,16425,344]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,31,17342,26367,1709183,6112735}:Finset ℕ)) pp lp left wl qs 6 [[1051146,19567690,847258234,5062962338,23869829810,156024455882,0x2c1f2ca5b5d13c,321491169630019,116380798297,3524313792,106231164777,2402726776,1589485544,52488755033],[1049171440,56240416617,1050744968,858629784,2841038097,51829952,647145705,11905520,2051072,1467426450,34829977,37259945,739928,334512],[920177,16384,376]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,17,19,47,487,5016279624746,10372235502839,10869066821481,1237122305887705}:Finset ℕ)) pp rp right wr qs 6 [[262658,90343443,5247538,312393,1226809986,2810406129,4294967553,7107237657,268435456,4735839378,659495329454411,281474976736650,0x6fc29399ba6793,758527958673818],[0xde66d692ba1,257695621472,185322409160,8987667443617,132499971704,110343295608,71296806736,4294967296,1612076336,1676312,2776,39977,5214786,142921],[16783450,265825,4792,4096,2136,3149882,4198978,71753,1816,1248,65609,1144,12313,16425],[344]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,31,5934038,58360835,644260631,127573969227}:Finset ℕ)) pp lp left wl qs 6 [[1051146,19240010,552313466,1350314122,6442167458,1661769395891,5925055115963,281474978207555,88470365529,2187081352,86340700521,1801855200,1302211984,0xe060d10bae3],[26587041939179,328161887180611,109753465177,2701355488,102997423465,2145217696,1553751328,837255384842,1318262068538,25741699921,459602120,357567096,234121176,8676442937],[148029456,6490191113,135547472,67108864,1980141817,2427946761,42772568,41737171650,936604873,1446827753,30946568,1073742057,17806704,40016362210],[707685097,12736448,11057400,154858169,2735288,433544,1073751698,16958617,262144,241496,13616,376]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,17,23,31,47,181,1081,1581,2534,4615}:Finset ℕ)) pp lp left wl qs 6 [[1051146,18879562,26277879403,20423881394,268435456,681116393,13496160,983935114,1790453906,47980705,67109041,1332936,573864,262144],[11480209,216400,12944,376]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,31,47,143,167,217,235,1002}:Finset ℕ)) pp lp left wl qs 6 [[9737,2624026,286331184,5411394,9737290,16783442,332897,6240,4344,3056,143441,2656]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,23,47,137,724129,3527786,21352595,321215817}:Finset ℕ)) pp lp left wl qs 6 [[9737,2624026,18088585,1099512458931,0xc449d38db2bc,117402907330,6901565193,180247088,35321722162443,14410021177,17179869521,268435456,122989744,149777968],[5064757262555,1380621545,31791696,102821379818,146730500858,2915196169,52704608,40104480,29520400,25101968,12627440,15915048,22368793282,446395081],[823406825,15917312,595172073,10795552,5982872,5378626,9671754,16783442,329313,6160,4304,3024,142929,2640]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,47,141,181,1267}:Finset ℕ)) pp lp left wl qs 6 [[1051146,685089402,852968137,1960981737,4294967585,67108864,22273681,624376,416]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,17,19,31,47,1345046,2275195,20923419,180613601}:Finset ℕ)) pp lp left wl qs 6 [[1051146,19240010,554738298,1364863114,6697561250,1963557957299,0x9987070b8cb,70368745508619,0x811e2975d53b,3341936613202,68719477081,1096051536,954028992,41664598361],[736037848,599136376,17254475073,268435456,266336264,274877924090,6203847433,136315472,75204240,45731536,55431803586,1073742025,2576654569,67108864],[1314619625,27201760,49372117730,900908265,1073742073,16777216,14076400,162483897,2888536,439712,1073751698,17068185,262144,243400],[13624,376]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch4_6 (mem : p∈([19331153,20137547,20651681,38667113,39953299,77314697,79906597,618517573,618673793]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,7,11,13,23,31,43,47,61,127,191,223,367,383,487,733,751,991,1471,1783,3583,5503,7927,8191,11467,15493,16381,28447,28663,31231,56893,131071,262111,524221,524287,770047,851863,1048447,1048573,2096893,4194271,7995391,13631383,15990781,16777183,31981567,33292033,33554167,46972927,58701823,63463423,67108351,79906597,93211903,109051903,195591937,260046847,309298447,322200751,536866807,618673807,1073733343,2147477503,2147483647,4261412863,7455131647,68718952447,238564208671,314247222151]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,223,233,852616085314,24262199830165,671821402620953,10369850691057051}:Finset ℕ)) pp lp left wl qs 7 [[4199434,78392394,3418774690,21361622242,126452009210,9007199262264715,358632816442826,0xd8145cf54211,0xbaee4e22c9121a,3050144168144,2866271118832,32544751096,0xedd23846edca,73557556680785371],[4503599627437570,1099511627776,309107897472,7534944486913,68719476736,40251604800,2563904725497,29309770584,4294967296,1899872561,16777216,2192848,5936671954,70876377],[76389617,763672,339288,1842329,16384,376]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,37,67,83,233,839,913,6097,8390,25863}:Finset ℕ)) pp rp right wr qs 7 [[1049602,722079763,20980786,624713,4951661738,666616660433,7852071848,151948537,1728464,2776,79913,20849730,285769,67123298],[531569,4792,4096,2136,12591162,16786498,143433,1816,1248,131145,1144,24601,32809,344]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,31,41,86024194,542580143,13215269405,18952454631}:Finset ℕ)) pp lp left wl qs 7 [[19465,10490906,36348089,8796097511675,0xdbd2a25488904,78941671950603,64050206033,880095400,0x4a6cad366b153,137438953825,4294967296,17592186100122,145459554737,1306599640],[1073741824,706473320,43781832,46499619444003,3365464369,5533414721,51528144,493820878130,770755174714,8368268609,67108864,54714112,4702972225,41259952],[30139128,14685176,2147483961,16777216,95247173898,967687441,1844292913,16777216,1290201393,11861240,6296384,21505090,38677578,67123290],[658545,6160,4304,3024,285785,2640]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,17,19,31,47,6713135,44552642,2327449859,96622348503}:Finset ℕ)) pp lp left wl qs 7 [[4199434,76950602,2219334818,5462454458,26843446498,0xe6aed4480fb,87830777861395,595462895481155,0x72cec1f62bd63,27671966696826,454487280009,865793178081,7633341736,2411795384],[141825275273,1379180064,1073741824,44122679665,321984688,268435456,1099511669050,13695166785,157081848,81120720,47853912,225425525002,2147483921,5362696497],[67108864,2682680625,27938800,199824415018,1826754865,2147483961,16777216,14271224,325769473,2896648,440024,4294995154,34147545,262144],[243496,13624,376]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,173,677,173383,439205,459006,2444401597}:Finset ℕ)) pp rp right wr qs 7 [[1049602,101049831444,30680114,2147483921,8589934897,549755814305,0x3bb924c4afdf2,0xa41d68991f9,442584482088,117477717824,4096,94249,26485826,58077258],[103692386,141704306,1531001,16040,10600,7928,524401,4096,2920,14557242,16786498,176201,2352,1472],[131145,1328,496,25625,32809,360]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,31,113,120042516297431,7203448166886745,88297196131070918,13583988617650065483}:Finset ℕ)) pp rp right wr qs 7 [[1049602,1275991075,18359338,42750723171,1251173676481,2907898308089,38853697024,4564113,1073765554,8388793,92336,78120,28656,2320],[2568101947,42869826,15487481931,0x9b249d3260bc,0x80000052951b,6407086978378,128802725209,303594512825,2236470816,461612688,2717372949818,0x40000003564c16c,1379231504,1073741824],[1073741824,776959576,28661301593,268435456,67108864,200273145,2776712,134217977,1400176,931648,1381505,15392,9288,4296],[34089034,8591782995,566385,5152,524401,4256,4096,2680,260177,2432,992,4068378,32809,480],[280]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,173,677,4147,5593,26815,37536942}:Finset ℕ)) pp rp right wr qs 7 [[1049602,101049831444,30680114,2147483921,8589934897,0x3bb924c4afdf2,0xa41d68991f9,442584482088,117477717824,4096,94249,26485826,58077258,103692386],[141704306,1531001,16040,10600,7928,524401,4096,2920,14557242,16786498,176201,2352,1472,131145],[1328,496,25625,32809,360]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,31,71921263622935,4931259732590178,12352839148136977,130432268876129099}:Finset ℕ)) pp rp right wr qs 7 [[1049602,1275991075,18359338,42750723171,5545024557561,70773480112,4564113,1073765554,8388793,92336,78120,28656,2320,2568101947],[42869826,15487481931,0x9b261d3260bc,0x80000052951b,6562683991370,137171424601,354584228281,2692899104,474903840,2744975402298,0x40000003564c16c,1505088840,1073741824,1073741824],[843155968,29055755609,268435456,67108864,200304889,2777296,134217977,1400328,931712,1381505,15392,9288,4296,34089034],[8591782995,566385,5152,524401,4256,4096,2680,260177,2432,992,4068378,32809,480,280]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,31,3208582533,10896299755,55335917662,1430346585731}:Finset ℕ)) pp lp left wl qs 7 [[4199434,76950602,2219465890,5463371962,26860092642,0xe75874480fb,88959934829843,641462515315011,0x800000062bd63,48255936284026,1759802464745,15864433256,4860780848,196934406537],[2116347784,1277211904,48330227057,356802608,281870408,1099511669050,14154132801,164933752,83165344,48558152,226606614794,2160000273,5431663921,67108864],[2699829553,28177392,200565758250,1834689841,2147483961,16777216,14333216,326021377,2899192,440120,4294995154,34150617,262144,243528],[13624,376]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch4_7 (mem : p∈([2577607891,4948140577]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,7,11,13,23,31,43,47,61,127,191,367,383,487,751,991,1471,5503,7927,8191,11467,15493,31231,131071,770047,1048447,1397761,2096893,7995391,15990781,31981567,44728351,46972927,63463423,93211903,195591937]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact check_fields (Wits:=({3,5,7,11,47,67,89,127,617,36935,51982,251119,331851}:Finset ℕ)) pp rp right wr qs 6 [[262658,90343443,5247538,312393,1232283274,4736168657,120364392697,201971129352,74962617,1701720,2776,39977,5214786,142921],[16783962,265833,4792,4096,2136,3149882,4198978,71753,1816,1248,65609,1144,12313,16425],[344]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,17,23,31,113,22028209193906,604076702297541,6504302434400455,21150969388697239}:Finset ℕ)) pp rp right wr qs 6 [[262658,159615523,4592170,5344075355,1292528354064,2282113,268445330,4194457,92336,78120,28656,2320,321163323,10719810],[1936136779,0x9b272caa89c,17592186974915,1652375043298,68719476969,186424371993,2863338008,478925824,688283007194,0x4000000450c0f4,1546242240,1073741824,1073741824,864642136],[14586429673,268435456,67108864,100157113,2777472,67109049,1400368,931728,690801,15392,9288,4296,8524874,1074174035],[283241,5152,262249,4256,4096,2680,130129,2432,992,1018394,16425,480,280]] (by decide +kernel)

end

section
variable {p C D i j : ℕ} {L R : Finset ℕ}
variable (pp : p.Prime)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p)
    (left : C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q)) (right : D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q))
    (wl : |(∏q∈L,(1+1/(q:ℚ)))-((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000)
    (wr : |(∏q∈R,(1+1/(q:ℚ)))-(5/8:ℚ)*((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000)
include pp ord left right wl wr
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_0 (mem : p∈([7,13,53,103,107,109,431,827,853,1721,1723,1733,3413,3467,6607]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,11,13,23,31,43,61,103,127,487,991,1723,1951,3967,6823,6883,7873,7933,8191,15493,15583,15607,16381,31231,54583,63463,131071,220543,873727,1048447,2029567,2096893,27740863]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,21}:Finset ℕ)) pp lp left wl qs 6 [[4097,50430987,1050642,1509922,228822059,268701235,5804090,127041,249417,4096,2456,76353,1960,1512],[4198458,65601,1624,1304,65601,1152,504,24105,456,1050650,16417,31281,576,344],[15905,280]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11}:Finset ℕ)) pp rp right wr qs 6 [[6819898,4096,5168]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,7,23}:Finset ℕ)) pp rp right wr qs 6 [[4198434,1048657,22400,1544]] (by decide +kernel)
  · exact check_fields (Wits:=({1,3,5,7}:Finset ℕ)) pp rp right wr qs 6 [[4096]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,23,26,29,35,87,253}:Finset ℕ)) pp rp right wr qs 6 [[50721,262209,1048657,16384]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,6,7,11,13,35}:Finset ℕ)) pp rp right wr qs 6 [[26657,5312562,239169,597577,15528,2832]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,10,11,13,23,33,91,181,4163}:Finset ℕ)) pp rp right wr qs 6 [[37921,9867314,4295366219,4094553,673065106,1391111330,39812273,92294353,159654105,3030120,597840,245080,1048673,21936],[16384,4864]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,15,23}:Finset ℕ)) pp rp right wr qs 6 [[262209,25264]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,59,65,161,181,362,3009}:Finset ℕ)) pp rp right wr qs 6 [[61473,284225,1099549908076,25380332147,562963594,13763217,24122545,2410361538,45291209,856984,688160,16777393,272568,8308369],[16537265,262144,10960049,204680,327001218,4318353,8722097,164848,8547505,153048,4194449,96240,102272]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,23,47,65,66,181,329,4163}:Finset ℕ)) pp rp right wr qs 6 [[40481,11374642,2529377,268444794,4798097,645049514,12761265,262144,196920,106648,5912]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,22,23,39,161,181,905}:Finset ℕ)) pp rp right wr qs 6 [[38945,10326066,67115082,673065106,1391111330,39812273,92294353,159654105,3030120,597840,245080,21936,5168]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,29,37,181,197,222,2255,23443,68237}:Finset ℕ)) pp rp right wr qs 6 [[31777,7114802,19698242,66262378131,122919038107,42697393,109438161,3130920,54289593,67597009,1510416,612600,255272,262144],[6952,4096]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,43,47,269731,915538,36958629,52741285}:Finset ℕ)) pp rp right wr qs 6 [[60449,272961,256645714,30417553,0xa871e8f3ae3,7147359473,434138968,343206149874,15109183745,221926904,14276091137,221926904,66899168,268444810],[4635281,118360,95992]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,7,11,13,17,23,34,37,149,407,805,5811}:Finset ℕ)) pp rp right wr qs 6 [[31777,6983730,18879042,411018338,67109073,1449416,735784090,10529969,208056,216768,6544,4096]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,6,7,17,73,119,181,905}:Finset ℕ)) pp rp right wr qs 6 [[262209,11350161,24183473,727408]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_1 (mem : p∈([6823,6949,13109,13219,13759]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[31,61,127,487,1951,3967,7873,7933,8191,15583,16381,54583,63463,131071,209743,249727,262111,524221,524287,1048447,1048573,2096893,3995647,4194271,16777183,33554167,67108351,255721471,511442941,536866807,1073733343,2147483647]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,46,59,91,181,905,3009}:Finset ℕ)) pp rp right wr qs 5 [[30977,144913,2616002091,140740666,6881601,12061265,602590298,22645601,856984,688160,8388689,272568,2159169,4361041],[164848,4273745,153048]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,14,17,23,33,65,391}:Finset ℕ)) pp rp right wr qs 5 [[14849,1565194,4195090,20792346,2612289,140659274,5097809,187840,158072,25920,4536,3664]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,17,47,71,137,221,389,470,29181,29953}:Finset ℕ)) pp rp right wr qs 5 [[8388673,110146489963,254427680883,19762549650,2415095225,104990424,1001736361,1453936825,58678152,17179873930,31329616,42768676770,2418285241,105183448],[49462240,15331423386,17179874722,595342249,21598688,16777216,16777216,4294972034,6267204234,308349841,617750433,31315960,462491041,16777216],[6726160,4294972042,134217873,7765376,5934080]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,6,7,17,23}:Finset ℕ)) pp rp right wr qs 5 [[131089,2097217,109928]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,19,31,233,63899815990933,486801726696943,75896315601408830,173927774667384393}:Finset ℕ)) pp rp right wr qs 5 [[20737,3006986,76089378,137439104875,841498769,8796093224883,103789983441,227004911081,8939581448,64842844361,0x9fadcd31eda,674394088931043,56769096040434,4222371630329],[942753650712,84148158272,940159699449,46710090648,30256934776,12695591312,330517200,233924241,536871073,18537496,7413696,4977489,193896,6424]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_2 (mem : p∈([27277]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,7,11,13,23,31,41,43,47,61,83,103,127,163,167,191,223,311,331,367,383,433,487,617,643,733,751,761,823,853,991,1231,1303,1471,1523,1531,1663,1777,1783,1951,2851,3061,3301,3463,3583,3967,5701,6121,7873,7927,7933,8191,11743,15583,16381,48991,63463,94207,131071,228223,524287,872863,1048573,1811527,2013457,2509483,2991103,4194271,16777183,23928577,28984447,33548287,33554167,47857153,57968863,67108351,536866807]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,29,31,12810265755617165,107767967276363093,408593480812707478,76019883525182488593}:Finset ℕ)) pp lp left wl qs 7 [[1049602,68803889164,0x5d1420305080c17,685420794,8389017,98344,55280,0x800a111e305d,30622112931,441617634,1073794330,32533913,7741824434,110107065],[134218193,1259320,556360,88928,5444937,7662969,8389017,80904,16384,16384,430807150249085,1063823650,12425625,19060145],[167992,8389017,76600,16384,291410202,2780449,3492169,31696,21344,12656,12184,6216,4096,4648],[19673130,1348974559332,0x7f64a84f182a4c87,0x65ed6a84c84f5,26870177503500,6959713674,134218193,1338440,18854767026,68719538642,753024481,956419561,8007552,4523432],[1477752,4295019914,56552857,2643459368371,0x4b7a63c76e9cc,0xa698fbd78edd4,0x17e1f561c07ef5e5,0x663a9262c48701fd,0x3b8ff434b951e24,0xc0d50d4972a3b,46537364680274,549755814489,1249881221729,11657886192],[549755814497,4294967296,275755976281,3019949000,2061196968,18528769093202,175288924761,1674548544,1331204384,137438954073,1158323368,1073741824,0x4fbce05971e23,0xf79f5e32e3a],[151234689625,1401896208,1073741824,104160294489,912551904,734231112,0x8f6205a4478d1625,93859905811716652,5658650419770,48683100737,54164878921,459434712,380329968,5534242775610],[47507059265,411820536,371142472,48723196481,417666800,380644056,4780055405114,40487949889,345382544,316307432,4690977038906,39671203393,337789048,309926792],[41387146817,349660720,323332816,3902114437674,225966416,231875576,201709616,0x9d38ab8701fb,15232045593,168924904,14253857305,153929512,99971424,7296246297],[66402288,7064034841,63953288,56062968,36712130606563,65672021342699,754860753394,8589935105,76873224,49631256,5465704961,45150064,31169648,2832464385],[20824576,16777216,0xf8349c07ef9ec,35184380542451,313199362554,18089672,17902912,16777216,16777216,274877972986,16777216,16777216,15157880,16107656],[12553848,19942111637979,248091964898,40907458017771,387188195826,469930281474,28239824,27129392,22765584,373934458370,2804555273,20368344,21497720,18465512],[2147484161,16683544,212460173802,240357277170,269852672506,15513640,16107656,14492216,14354400,10533744,817788385,139878922730,1197370865,10164056],[9206832,6399920,187473361,247530969,2092112,1634296,66373041,99023305,845984,15213977,22301105,195928,18146737,155816],[19036157031732,295621280107,4154641810,39673241,11562312114,17179929026,160837073,1628592,1325000,798152,46886321,477520,18596249,32156081],[262144,27585969,249728,1496108434,13651353,19566001,169312,127304,8389017,91000,95416,17593048020292,1169870194,11362713],[17097137,148728,103320,1317326226,11784601,128528,109968,8389017,80160,85336,6928753,63560,62456,6535417455788],[8364377,8486297,12141985,105512,0xa28ad5894f4,18061199585580,1673710986,16373145,27069873,252168,20300209,180432,1440402826,13063577],[18567601,159792,121832,9634201,102032,89976,6022505,57752,6230377,57480,47880,575582506,37320,40032],[23504,2214153,21192,2097393,18584,268473610,2371881,17040,16384,2097449,16384,14736,990361,188905674],[250255602,2097457,17200,16384,14080,104621226,795849,7552,7392,4600,255105,2312,43456648060981,3759812683],[8592831587,147609706,64144441523,3317093786,4989180330,51575217,581808,396688,254016,6181177,8389017,82840,40504,12656],[696497,7080,4096,432233,4096,2328,4515180619,8592834659,2115761363076,230844594,277387474,3014961,28208,19200],[268475698,2097465,18288,16384,1264849,11816,1161449,8368,7128,606385,5584,4096,59659394,4096],[3464,2528,63531409748053,271457,67131538,524465,4520,4096,6276791411,3080,475265,524465,4112,458913],[520369,4096,1680,278657,2568,2128,158817,2064,3911203955,1728,271489,2400,2080,792],[131169,1192,664,36905,9970746,109641,131169,1272,760,32809,392,296,15385,160]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_3 (mem : p∈([27283,54547,55009,55147,55469,109141]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,7,11,13,23,31,41,43,47,61,83,103,127,163,167,191,223,311,331,367,383,433,487,617,643,733,751,761,823,853,991,1231,1303,1471,1531,1663,1777,1783,1951,2851,3061,3301,3463,3583,3967,5701,6121,7873,7927,7933,8191,12241,15493,15583,16381,31231,62983,97927,110017,131071,253951,391711,499711,507901,524287,783421,887503,1048573,1566847,1685503,3995647,4194271,7928863,8126431,13854937,16252861,16777183,32505727,33292033,33554167,55880191,67108351,100278271,536866807,1788166111,2147477503,2147483647,2579030161]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,26,59,85,181,1267,1947}:Finset ℕ)) pp rp right wr qs 7 [[127017,608353,370799852899,544792,28350865,8635605426,17179930050,196207065,2702192,1617728,638368,37565873,407560]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,47,73,1239161570,4368513669,5416206103,1467536352323}:Finset ℕ)) pp rp right wr qs 7 [[129065,641121,8796101472731,183286301154,367135752698,8589935161,69791680,0x800000931e1b,0x800000274d95263d,0x67bd9939f3653,28715443502698,6436532272,5869139696,137438954105],[1662297296,1073741824,809344385756755,60628723289,111319700105,1073741824,8991928567410,553015768,611316960,361058296,34359738985,281431368,34359738993,268435456],[268435456,10464462409,93513136,73131808,2147484185,20341576,83550732794,825390593,1479662105,13965488,1091498521,9768592,5592920]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,6,7,11,13}:Finset ℕ)) pp rp right wr qs 7 [[85033,50475082,20314779090,244994521,68719542770,539904513,6756432,5578024,2640432,6880]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,13,15,23,143,181,1267}:Finset ℕ)) pp rp right wr qs 7 [[76841,40644682,268474546,10390929,2889800106,29541809,262144,227376,19304,5064]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,17,31,47,113,967,2830763,8973415,38855994,601321637}:Finset ℕ)) pp rp right wr qs 7 [[63529,28061770,76175458,1853671730,274877975042,0x6947328d0e13,445953124934195,69570444897,1073741824,34359738977,268435456,265160240,2211962757682,268435456],[137960256,67108864,24741024,3469793698,25851313,262144,33554873,262144,6616,4096]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,47,62404552447718,11508782946033149,216119881285841885,554337115645599399}:Finset ℕ)) pp lp left wl qs 7 [[1049602,68803889164,0x5d1420305080c17,542551290,50168,41000,0x800a111e305d,28038421667,377522402,7066897,1600964930,4295018866,87854489,0x4b7bcc07aedcc],[8589935145,200619512,5459918212104684,1216633839146,30502047289,0x9cf8e2f427a,121535114881,1073741824,806944608,102655208,0x3d913fc78b121c,302980659090979,286658398083754,2493456905905],[3374816321209,24590080320,2992147316409,21511118336,0xd77451ca54683,49708791712394,83711167516306,1801105211033,0x80000000ad56a3,304023592458922,2662796079793,28403035256,24963704592,2324729310897],[24370723656,21794330688,5799207360,4294967296,348748595857,4125864568,2332963440,253711760,1507976617514,4398046589498,0x5b3baffa13e63,21246673502842,321123516033,4399577512],[1826685464,137028472449,1086995328,923402352,282339112,126828944,11202019897,118395648,67108864,3265930793,33419912,25066088,109987825154,200001916426],[264366003738,2147484201,18326056,16777216,1909933609,16777216,8171976,8209624,73659825,134218201,1339864,22190513,207704,4294977],[43472,16232,16384,3176583939196,814130458,8519057,95280,48720,16384,268733714,2521369,24168,19392,11720],[5984,4096,4512,19542058,1316762304612,0x7804884f182a4c87,0x55256274a84f5,19495701746956,3105540482,33554833,50668977,529008,33554865,312080],[2423048578,24686993,34002353,319624,29337009,262144,10498449,112488,98008,17593031110956,192860700003,2121320842,20820369,33232305],[262144,24784305,220808,11027857,128856,128368,1112197514,9729425,103176,90872,62984,73368,1028305210,1073793386],[8389009,88760,74304,1073793418,8742289,91488,81680,43104,50528,5985644864684,818063562,33554833,73212337,1014904],[64448,9651535384820,17593031240996,1128974722,10205585,117528,99152,1081133442,9427345,99568,88048,8389009,77216,70104],[4927841,45368,5261665,47224,40544,508079394,31728,34768,21152,2097417,19264,2097393,17080,268472586],[2216225,16384,16384,2097441,16136,14216,955545,179075274,1822961,2097449,16384,13200,101606570,766153],[7208,7136,4472,252033,2280,43181770154037,3726258251,8592831587,141580394,56057692339,13244817,2640239018,23688625,215496],[183736,5033265,57376,34000,11944,672945,6776,4096,426089,4096,2288,4464848971,8592834659,2055631820932],[219179186,268473554,2769193,25496,17904,268474666,2097457,17104,16384,1218769,11312,1122537,8048,6896],[593073,5440,4096,58872962,4096,3464,2496,62981653934165,268385,67131538,524465,4432,4096,6209682547],[3032,469121,524465,4096,453793,512177,4096,1664,276609,2536,2104,156769,2040,3877649523],[1712,269441,2384,2064,784,131169,1192,664,36905,9970746,108617,131169,1272,760],[32809,392,288,15385,160]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_4 (mem : p∈([109147,109159,209717,209719,209743,211369,218227,220057,419483,443609,838969,845623,872747,872749]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[31,61,127,487,3967,7873,7933,8191,15493,16381,31231,62983,63463,63487,126943,131071,253951,262111,499711,507901,524221,524287,1048447,1048573,1983103,2096893,4194271,7995391,8126401,15990781,16249951,16777183,33548287,33554167,63963007,127926013,2147477503,2147483647,3604973773,8588877823,16374529663]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,47,181,753641,2606006,9239585,28609041}:Finset ℕ)) pp rp right wr qs 6 [[62977,298001,30771743267,1073745458,30875193,268435456,39587401,4399111794,79207033,1814744,1539624,7264825,16777289,286632],[14279753,262144]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,138,143,181,1267,5015}:Finset ℕ)) pp rp right wr qs 6 [[62465,293393,24251697699,736890418,16777273,3000834122,6029090402,147748473,3981400,2231488,893848,19193929,420056,5226553],[11387465,229960,10323529,190624]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,7,47}:Finset ℕ)) pp rp right wr qs 6 [[17179880058,3436354769,67108864,6100856]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,11,607}:Finset ℕ)) pp rp right wr qs 6 [[82596985,268435625,6711072]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,39,47,71,119,142,235}:Finset ℕ)) pp rp right wr qs 6 [[16777273,1099512324731,79050189994,4830190289,104990424,2003472585,2907873489,58678152,25068808866,616699561,1235500729,31315960,924981945,16777216],[6726160]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,10,11,13,17,47,91,103,187,14523}:Finset ℕ)) pp rp right wr qs 6 [[262161,17179880058,1073741993,2122720953,4197053137,67108864,5656288]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,19,113,233,3550234,4082091,22299977,443821895}:Finset ℕ)) pp rp right wr qs 6 [[64001,311825,1152323114,46958681,67108985,1287800,274878405195,1873059422331,2132811433,516398659794,751792668402,11094277881,199057248,207149648],[125312784,52226534042,1073741993,2310453433,63374432,1223446201,24758416,726264505,13123152,81987705,1889936,1377400]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,47,991,561781730455,1338685582461,2318912600402,2081347323118237811}:Finset ℕ)) pp rp right wr qs 6 [[41985,12485642,1259410490,0xd3e652caa48c,4294967513,67108864,77766405290,294855814834,214604996881,535905154841,281474976730922,7640237927225,9246775159617,162391673184],[68719476736,213324010257,527987858713,0x3c4cb7c7334b23,334049694240042,0x3a5fed6e15132,38218467149633,1099511627776,274877906944,94609059760,6524397013809,126145081760,67503035456,1951224009],[43735736,99978981042,157141775034,274877920970,8097273049,10756944617,201105296,74620496,53722608,38362056,1073742025,16777216,444096,6784]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,47,77,141,467,934}:Finset ℕ)) pp rp right wr qs 6 [[16777273,68719488170,185905884850,129033184,128993440,1073742025,20857360]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,47,113,1033,1073462,75609498139,154127902445,421194087651}:Finset ℕ)) pp rp right wr qs 6 [[31745,7144458,19957266,73732001851,17592217834052,2289736297099,4570502408867,3633436865,78760648,274877919418,281541008,104972832,21344616,4398047309491],[4525700985019,95206617794,1821122249,36111944,28113000,1278865609,23478112,19812992,1104873153,19981560,16777216,10569048,1865362875515,134430501522],[7266444497,171604464,492497024722,702180802266,904110096106,16499077369,1099511644930,17552923913,299789584,274260336,255784640,191851208,583977615082,10058858745],[174165416,156419008,585735337,1006769337,16777216,722477241,13044072,121442425,196179081,3590112,1376520,301560,346224,7088],[4096]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,41,293,4277,11645,99913,187206}:Finset ℕ)) pp rp right wr qs 6 [[16777273,23971375754,68719487650,39120712,3754486457,268435456,55219138226,68719489722,1126957769,21342560,16777216,16777216]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,17,19,47,73,94,95,233,13447,51027}:Finset ℕ)) pp rp right wr qs 6 [[262161,16777273,4294975050,1399174313,115014400,1273736]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,19,37,47,2622,207977,1182805,141479729}:Finset ℕ)) pp rp right wr qs 6 [[64513,321041,1651004579963,3846591185,67108864,53373643418,1102016681,4294967481,268435456,1437620921,33764616,716832953,13444392]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,47,935,1567,9402,69043,94507}:Finset ℕ)) pp rp right wr qs 6 [[64513,321041,1269337596027,1220336809,226126476474,429099825362,152315752,99907984,66078552,32903867034,766784169,1291348665,28852192,1006913209],[16777216,7994368]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_5 (mem : p∈([873083,873121,1677727,1677941,1690933,1691141,1691243,1745479,1745489,1745501,1760233,1760309,1760449]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,7,11,13,23,31,41,43,47,61,83,103,127,163,167,191,223,311,331,367,383,433,487,617,643,733,751,761,823,853,991,1231,1303,1471,1531,1663,1777,1783,1951,2851,3061,3301,3463,3583,3967,5701,6121,7873,7927,7933,8191,15583,16381,31231,63463,126943,131071,253951,262111,507901,524221,524287,1048447,1048573,2031103,2096893,3355453,3490957,3520897,4194271,7995391,8126431,15990781,16121887,16252861,16777183,26843623,32243773,32251903,32505727,33548287,67108351,214748983]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,23,77662,236467,6716253,28139165}:Finset ℕ)) pp lp left wl qs 7 [[1049602,68803889164,0x5d1420305080c17,562474234,54584,42888,0x800a111e305d,28441074851,387090658,7512337,1788528962,4327000434,172775873,2291344],[17179926946,518576577,821880297,1164530169,10001856,1155872,25790881,249416,4454721,45600,16384,16384,3206648710268,848078106],[9001361,101512,51408,16384,272403730,2562329,3155265,28192,19696,11872,6016,4096,4536,19542058],[1323204755556,0x7934884f182a4c87,0x57996274a84f5,20451331970316,3537553794,33554833,64343457,738848,38749601,374896,2678245762,28189073,39657889,385832],[33452449,262144,11083153,119720,103448,17593031110956,205007404387,2314389898,23257489,33554849,294608,27658657,250504,11849105],[17986977,157400,17648033,151120,1163053450,10230161,109224,95528,65488,76376,137159946555,1073793386,8429969,94144],[78040,1073793418,9144721,96216,85424,62984,44656,52224,6073691694252,852404426,38934929,115930529,230363585,2607128],[8389009,73112,9881316135156,17593031240996,1195297154,10906001,127160,105920,1129105794,9896337,105184,92416,8389009,80560],[72848,5085537,47088,5405025,48704,41632,518434082,32560,35568,21520,2097417,19568,2097393,17320],[268472586,2241825,16384,16384,2097441,16344,14216,961689,180648138,236098802,2097449,16384,16384,13344],[102130858,771273,7264,7184,4496,253057,2288,43181770154037,3726258251,8592831587,142497898,57282429107,14449041,2946159002],[26895777,250240,208408,5197105,60160,34952,12056,677041,6824,4096,427113,4096,2296,4464848971],[8592834659,2066369239172,221145266,268473554,2808105,25920,18112,268474666,2097457,17296,16384,1226961,11400,1129705],[8104,6936,595121,5464,4096,59004034,4096,3464,2504,63256531841109,268385,67131538,524465,4448],[4096,6209682547,3040,470145,524465,4096,454817,513201,4096,1664,276609,2544,2112,157793],[2048,3877649523,1720,269441,2384,2064,784,131169,1192,664,36905,9970746,108617,131169],[1272,760,32809,392,288,15385,160]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,23,31,113,18174,24871,1228085,141097337}:Finset ℕ)) pp rp right wr qs 7 [[125993,601185,291007413603,4838050186,17179926962,162038209,2113064,1389952,2328399764899,533810184682,4030571556426,31128512089,4398046593642,34359739009],[305058176,268435456,34359739009,268435456,43478832,164608449,1898552,1599528,18709905,37120417,459456,33554849,276488]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,31,47,91,141,155}:Finset ℕ)) pp rp right wr qs 7 [[1145329129,549760076282,15271523857,109975838305,244456218257,2644856040,48806912]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,29,31,37,47,1846,4403,6355,5916783}:Finset ℕ)) pp rp right wr qs 7 [[33554833,9249052355011,1099511698930,76124036745,729382336,67108864,152383059426,2147484137,8589935097,598971824,2357520889,29047752,147040304626,1398072825],[13949656,10922160]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,47}:Finset ℕ)) pp rp right wr qs 7 [[524385,67108864]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,26,31,47,71,329,1581,40115}:Finset ℕ)) pp rp right wr qs 7 [[524385,40675729,5325378033,13123974665,823183888]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,47,113,233,329,339,1165}:Finset ℕ)) pp rp right wr qs 7 [[524385,33554833,17179926946,69569168,1320344]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,23,31,47,113,115,403,1567,10969,15933}:Finset ℕ)) pp rp right wr qs 7 [[129065,643169,16655329817,41099242097,270074360]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,47,113,2093,5358,20905,309349}:Finset ℕ)) pp rp right wr qs 7 [[129065,642145,165326157258,415666206170,250894520,4147016445498,5326758030930,60536612441,845238112,466316176,34359739001,278821704,2147484153,21558168]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,47,138,799,53417,86185}:Finset ℕ)) pp rp right wr qs 7 [[129065,641121,8796101076419,261995296202,7202410025,8589935161,67108864,3232521721,4624842281,40491784,102214596058,1073179113,2145795577,16777216],[1415688697,13242544,6581424]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,13,31,47,65,83,467,581,1023,21949}:Finset ℕ)) pp rp right wr qs 7 [[85033,50606154,20943084081,34359738945,426525376,6912]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,6,7,11,13,47,77,97,235,1261}:Finset ℕ)) pp rp right wr qs 7 [[85033,50344010,17179926954,68719539650,2147484137,677901309434,9510741545,102741672,48915560,5923488,1594232,6864]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,7,11,13,47,53,77,94,159,991,12883}:Finset ℕ)) pp rp right wr qs 7 [[84009,49950794,5237822866,1099511700002,11435068977,116441960,68941648,470032,6792]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_6 (mem : p∈([1774433,3355453,3355853,3355873,3382277,3382297,3382517,3490957,3491651,3492287,3492487,3520483,3520607,3520901,3548851]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[31,61,127,487,3967,7873,7933,8191,15493,16381,31231,62983,63463,63487,126943,131071,253951,262111,499711,507901,524221,524287,1015423,1048447,1048573,1983103,2031103,2096893,4194271,7995391,8126431,13530067,14082427,14083603,15990781,16121887,16777183,26843623,27060133,31981567,32243773,32251903,33292033,33548287,33554167,54116431,64502791,66572383,129006853,214748983,216481063,257917441,1073733343,2147483647]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,47,77558,430865,63018681,224665357}:Finset ℕ)) pp rp right wr qs 6 [[31745,7144458,19957266,74470199355,17592217834052,3307224148619,2891589321,67108864,5648493097147,8320298365635,246667196106,4954611929,182957176,74935424],[2708708057,61819968,41571288,2031207625,42320352,25953472,68719490762,1073742041,16777216,16777216,2297179055227,322810755810,6592301801,122776320],[89886440,772503209,1145983169,22765400,948842177,16777216,127851129,209768073,3884864,1417768,306448,350504,7088,4096]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,31,65,93}:Finset ℕ)) pp rp right wr qs 6 [[687197865,3123642561,54987919145,122228109193,2644856040]] (by decide +kernel)
  · exact check_fields (Wits:=({3,7,11,31}:Finset ℕ)) pp rp right wr qs 6 [[16777273,1073741824]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,41,47,137,977,1447,2821,136018,156005,401547}:Finset ℕ)) pp rp right wr qs 6 [[16777273,28656511626,71560833698,166452328,15959488289,268435456,68719489210,70579009218,1676884697,35422448,20790480,17230488]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,13,19,31,133,233,887,1209,2563,4435}:Finset ℕ)) pp rp right wr qs 6 [[262161,20640825,111838578025,4294967296]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,17,31,47,113,286,23359,8339061,16159835}:Finset ℕ)) pp rp right wr qs 6 [[262161,19480121,2786480335499,110863985314,268435456,20343455521,451538496,71210873018,96113407682,2309207769,49349488,28437504,23464200,13475912]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,17,19,31,229,233,4334603,9184044966,44618365835,196438537403}:Finset ℕ)) pp rp right wr qs 6 [[262161,16777273,63866953,23093226106,2092859561,65947842002659,0x8212c577d95c8fd,0x100000017d95cd25,701717087246683,1099511628201,19788706248,70368744205218,1166072712617,24457691960],[19767422080,4294967296,399183556630875,225270301073,4294967296,0xd1c048ce57a,344109649809,562340670369,10074756232,4294967296,1705993904,85786596193,2677337944,85779088761],[1432826296,1073741824,0xdb27ddb7d95b,69200705889,1810563968,69195820921,1085266976,888760328,43824871265,919264648,43822911865,628605776,532579064,4503599718944036],[83371637462323,1527020017490,22194446681,413589264,432947032,18491648345,333859120,360791296,1195072182098,17179869529,298580360,327352512,17179869529,268435456],[284353856,1099511650130,17179869529,268435456,270595440,620012737,11322144]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,23,31,39,47,113,115,791,1457}:Finset ℕ)) pp rp right wr qs 6 [[64513,321553,20549621065,270074360]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,19,31,83,269761778,2113539005,22688444001,218335189933}:Finset ℕ)) pp rp right wr qs 6 [[64001,311825,1116704298,41749593,964512,274878405195,74572219555436,281474978274651,95974134129,1766331888,1073741824,1073741824,48407030402,83925969562],[169299163306,4503599718942948,0x2dc5698df65724,0x45a2452e17d95c,7509060837730,272304463745,4294967296,1793158680,7508311892346,2141928672,1792948752,1191325832,1074953976,64533416289],[74773872001,1075034544,64529875833,997624784,727318832,1294197708626,18700278617,327889096,350336640,17179869529,268435456,287746568,47139560,196899027138],[299801361634,5725105393,101040624,80771824,54588144,1073742017,19272752,25059371674,482333865,777560769,14207016,598579905,10526448,6404440],[73934969,1674656,1259408]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,47,193,15228254,728824159,1567565493,16576389665}:Finset ℕ)) pp rp right wr qs 6 [[63489,303121,43461610019,1852247602,74745916586,274877919410,55753310497,133744596889,2063339528,611850760,29169744,3035242408587,6023726049955,4294967505],[97937648,285918639298,19734890265,20748536641,384620520,122377088,27912904,4468673163451,5608531932355,117636019922,2232689881,44045528,34652352,1576901337],[28881088,24522408,1369228497,24638208,19044600,13993096,12601913,28155465,63914073,67108985,1533880,17347657,365568]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,113,233,16874,1354917,9910655,15975827}:Finset ℕ)) pp rp right wr qs 6 [[62977,300561,36285155875,1203146290,4294975074,79223929,2054784,1364496,286775549003,92849878186,276714337474,1101222139674,1112982804290,20027469145],[366318560,311094816,298783352,115633928,27456408,80907897,1860624,1572520,9318457,18464329,455704,16777289,275464]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,26,47,53,317,991,7473,54505,68789}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,35584879250,1073741993,3623726785,268435456,1078311105,25326824,6904]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,7,11,13,14,47,97,141,1067}:Finset ℕ)) pp rp right wr qs 6 [[42497,12583946,4294975058,19033959034,5137874145,8545385729,166388320,617006785,11924864,1778824,6872]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,31,47,467,991,2534,3445,65847,337931}:Finset ℕ)) pp rp right wr qs 6 [[41985,12485642,1298371642,2186248377,274877922010,810150183658,1099511645450,27028082449,938902256,393029984,17179869497,268435456,80739464,464224],[6792]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,37,113,233,2172651,5775145,493441109,18376971206}:Finset ℕ)) pp rp right wr qs 6 [[31745,7144458,19990034,76380704827,17946821071428,274877919930,1073741824,115715176,68719487634,1906517161,10053186849,177901720,2283446465,62085368],[9426051706,253701257,17179880098,273066665,5699816,5119936,2667176,1532568,319376,361664,7096,4096]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_7 (mem : p∈([3548863,3549101,6710887,6711713,6712129,6764981,6765019,6981967,6982009,6985009,7040933,7041817,13421917,13423451,13424231]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[31,61,127,487,3967,7873,7933,8191,15493,16381,31231,63463,126943,131071,253951,262111,499711,507901,524287,1048447,1048573,1983103,2031103,2096893,4194271,7995391,8126401,8126431,13964017,15990781,16121887,16248703,16248823,16252861,16777183,26846851,31975711,31981567,32243773,32251903,32505727,33292033,33548287,33554167,55856071,63463423,65011447,66572383,67108351,214788127,260045791,429501343,507707383,511611391,536866807,1073733343,2080366303,2147483647]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,13,31,43,47,233,183711533974,4966502940352857,31431354243402685,88511995147427537}:Finset ℕ)) pp rp right wr qs 6 [[31745,7144458,19957266,74845589563,17592213639748,0xf77ed2a9a47c,6330472617,998606376,7895641663643,0xd07990baaa3,539808738986,1073741824,844514576,4380560057],[8940412689,160586280,67108864,3497285801,68437856,39491288,68719488682,1193394873,22886856,18450656,16777216,2597872803947,0x1423082d54cb232c6,0x40000001adf6b],[70368744207266,1543509632969,36562549016,19241547568,14844169560,4294967296,0xaab755385f552ed,0x484c5ffe17d54c,114041086801,6213561616,141646527361,3765584792,80419608449,1776219784],[1567004504,50141326673,1073741824,62501115265,1073741824,42355584897,782359736,826232512,19929485129,273523888,1594314380618,23339943761,439302888,455263072],[19810298193,361677200,386491008,919023249,1413412001,29976424,1073741985,17130920,131315817,217293945,4051160,1439328,308944,352680],[7088,4096]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,19,31,233,3698409,226200895,1866191761,6606963722}:Finset ℕ)) pp rp right wr qs 6 [[31745,7111690,19760658,68719808571,148333990467,63258697,21902926954,108332460690,419735974058,70368745571523,0xb58e3555d513,5266897000274,157989485401,753427096505],[13641903088,2468187872,68041518937,1285978816,1063074936,18036322641,314881496,268435456,9441950993,165749496,33410760,579431585,10465520,4294974034],[110081129,2704568,1298736,789280,262144,262144,6984,4096]] (by decide +kernel)
  · exact check_fields (Wits:=({1,3,31,53}:Finset ℕ)) pp rp right wr qs 6 [[268435456]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,17,29,31,35,47,141,527}:Finset ℕ)) pp rp right wr qs 6 [[16777273,2805396633,18366621977,430928192]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,19,31,131,217,233,397,1165,1381,52007,78717}:Finset ℕ)) pp rp right wr qs 6 [[10942009,50972745,1230158993,2119720293650,68719477073,152812042121,3107323664,762581632]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,17,19,31,233,1398,3619,9605,233833}:Finset ℕ)) pp rp right wr qs 6 [[262161,16777273,4294974026,1753303697,1455973913874,34007950673,706131752,425986784,1285072]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,19,29,31,113,397,994,10509,33745,128383}:Finset ℕ)) pp rp right wr qs 6 [[262161,16777273,66953289,31225554026,0x32c7d89617d54c,68139674449,1498132344,68719477121,1356626792,51114945921,1061980632,1062773232,933235361,16777216]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,17,23,31,47,587,12586,101361,317015,904466623}:Finset ℕ)) pp rp right wr qs 6 [[64513,321041,1987087768683,9666294703247060,5345164832,38363988865,736492048,592272320,665420792,68719486090,32030264,2625442465,4682948825,85150848],[925651617,16777216]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,17,19,23,31,5623,6761595522,54599829067,1782152231119,1958930389645}:Finset ℕ)) pp rp right wr qs 6 [[64513,320529,1099512224875,55557858418,9051526931595,76289815132355,1171522685385,26397036928,27619391305,405870272,268435456,0x10f1339d3444e36c6,0x4fbf885595d114,1099511628233],[19350428552,0xa443154595a,73385530553274,1448842499017,31288762720,24002855616,5223006672,170721837921,4914578464,1909777088,0x786af53653142e5,0xdbc985585d4c50d,7798601408842,4294967296],[2950231552,477269147016523,17592186070386,70368744207298,1248955644361,28430507488,24282429192,4491569592,179279549313,286860003249,5004451384,176312290193,3175371080,68719477105],[1101050736,68719477121,1091967760,1073741824,0x3139e5ce165314,388177033976139,170748888929,6227960040,141739903873,3769810224,2044760624,61290393441,1073741824,64840121217],[1073741824,976022336,0x30449c5617594c,3812878146914,68719477105,1225325792,1073741824,4051117564274,68719477121,1187525968,1073741824,61385313665,1073741824,953650168],[31910992737,37083356017,673174296,2332390056306,40924256641,725900768,636994368,99942025974035,2181158490946,2742820036938,715634976,765059656,532468616,28591684937],[429426944,355951776,1477069198146,26794932041,397407672,333667864,20423983945,290054152,268435456,39625952,1318251681,27301368,23377749130,476931729],[903431329,16777216,629891233,11533536,6129992]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,31,61,113,233,540213505,3200287387,19500267354,585022566163}:Finset ℕ)) pp rp right wr qs 6 [[62977,300561,35767159331,1167363634,4294974042,70157929,1770032,1232800,274878339147,2481409563235,1099511649530,17788041041,319266824,268435456],[44351141916851,0x1288141985f55305,11468283448,119449958225,7378643424,148320049537,4077748296,83072241537,1860183520,1618566536,70368745608435,70368745608499,1257614268242,22929091417],[430005984,358256576,19537190745,355854320,305260992,18845776729,330747504,294459592,155784320,67509759138,1073742001,17854416,16777216,73621097],[1666424,1431520,9110585,17924681,435008,16777289,269648]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,7,11,13,21,47,143}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,6066272969,9636183273,213338656,6912]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,47,991,446165,24775751,56809887,119155858}:Finset ℕ)) pp rp right wr qs 6 [[41985,12485642,1271534650,281475017154684,55463923497,1174077800,2002442393,4294967481,129150104,161028974746,17803393150627,68719477033,1552073152,563187631306],[770122204394,14741411601,268435456,227929984,157689832,78307704,4346002633,78296728,1190010553,22807248,450304,6784]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,26,31,47,233,2397,35495,115801}:Finset ℕ)) pp rp right wr qs 6 [[203918953,1073741969,231500329122,17179869377,274877907353,4330903304,67108864]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,17,19,29,31,47,493,1767,2585,21434}:Finset ℕ)) pp rp right wr qs 6 [[16777273,68719486610,274877917338,46146780945,2022820984,719804192,1249814201,27544688]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,233,1381,4143}:Finset ℕ)) pp rp right wr qs 6 [[11182137,53659209,4294967296]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_8 (mem : p∈([13527457,13963853,13963909,14081861,14083621,14195417,26843623,26848513,27054913,27927919,27927983,28163777,28180183,53694107,53697079]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[31,61,127,487,1951,8191,15493,15607,16381,31231,131071,253951,262111,499423,499711,507901,524221,524287,1048447,1048573,1983103,2096893,4194271,7995391,8126401,8126431,16252861,16777183,27054913,31981567,32251903,32505727,32505793,33292033,33548287,33554167,63963007,67108351,127926013,129006853,214748983,214776427,223423351,227126671,260045791,260046847,536866807,893693407,1787380351,1787386807,2064113473,2147483647,3574773613,4261412863,8321465311,16374529663,16642930621,133143444991]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({3,5,7,31,113,339}:Finset ℕ)) pp rp right wr qs 6 [[262161,42803375329,1157380688]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,17,23,31,47,238,3499,117829,6360549,42215435}:Finset ℕ)) pp rp right wr qs 6 [[64513,321553,1914550921,5323415306482,2631917584,2597426744]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,31,3469,40119479094,27217586323631,72491364134539,41758763745141235}:Finset ℕ)) pp rp right wr qs 6 [[64513,321041,43286536794,117228118650,68719477049,1032054824,0x913ade2fb6cb,0x400000006796164,0x8a93d2b79b6b9b,0x648cea8a95c9,2061828543664,17592186044849,29097834164673,793248277288],[0xc04e58261c1,256142152448,75891772712850,1099511628185,25558581936,26769096144,1099511628185,20890937808,22547922040,68719476985,2034223024,861342704,1104773273,23240000]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,7,11,13,17,21,26,31,341}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,41296214249,1073741824,6912]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,29,31,47,107,18605279,49614415,18798656018,13825648022979}:Finset ℕ)) pp rp right wr qs 6 [[41985,12485642,1283035690,4816936444531,4294967441,4294967296,17592186807955,3035538406106,94123340009,4294967296,1073741824,47367423721,1073741824,75469720],[1852351657,40625064,456232,6784]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,19,37,47,233,1266415,2175173,36717542,2066350947}:Finset ℕ)) pp rp right wr qs 6 [[31745,7144458,19990034,75959143467,17676227612724,8031786640523,274877907289,5756746992,274877917858,127385376,118760872,45181592,65659478642,1336723593],[4294967449,169705960,1621272729,36292088,9125566546,242688609,17179878018,268435593,5405880,4881512,2569120,1506144,316480,359184],[7096,4096]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13}:Finset ℕ)) pp rp right wr qs 6 [[704817801,3311814809,122228109121,2644856040]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,19,57,233,7247,50729}:Finset ℕ)) pp rp right wr qs 6 [[10954793,51115073,1318663305,1099511628185,25091432216]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,31}:Finset ℕ)) pp rp right wr qs 6 [[262161,1157380688]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,17,29,233,761,403756352506,1876026413681,2000050776537,496455112439485}:Finset ℕ)) pp rp right wr qs 6 [[64513,321041,1542313252435,163641994378,0x6644eeacb0c0f4,0xf43912a552a,0xc2411d797dd53,0xa0f2a8db678a,281474976737690,7129554825121,182481997072,70791706936,68719476736,70368744204154],[1376558370201,31874091600,22045688792,16884502120,4294967296,0xf07e84dd52a,0xb91f5bc37dd53,0x8a552de76b9e374,339930101376,0x33347b8d9ae99b,341222259813282,7523055867817,179408181080,110246208144],[4398046511529,70208400096,68719476736,4070424676265,68719476736,42986158672,70368744204154,1272954267033,29069233576,20666481032,15870523032,4294967296,0xe5f6107db52,274877907305],[5137210792,4294967296,0x964e6435b52,187899751785,3418348864,2869551672,46937488,46581686906,1073741961,2889872537,87442664,1209598105,26309592,655242393],[12081296]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,47,113,56548802,2045519815,14374035403,106331312571}:Finset ℕ)) pp rp right wr qs 6 [[64513,321041,1204097160787,68719485530,4503599697605300,4398046529274,105995603225,4911174224,1615983520,1560303911634,2461892823818,627915096,698847144,347898992],[17179869449,268435456,266336264,164978666650,274877919410,75306840,67108864,45772456,30190150266,676140169,1104348825,23227976,889473177,16777216],[7491752]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,31,741,29270,43571,215047}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,78618927730,113355585825,309180802865,0xff92a6ca7b9,274877906944,2067219823322,68719476969,2285879280,751886320,6904]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,23,31,37,47,149,43381,118622,483505,498387}:Finset ℕ)) pp rp right wr qs 6 [[41473,11961354,268438050,41743417,1300987681363,17179869361,5240789176,460682889,1073741977,18062528,676572313,13382184,129472,6376]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,13,17,23,47,233,6149,9635,16077,1063979}:Finset ℕ)) pp rp right wr qs 6 [[16777257,1171161389139,274877918354,359506118473,12342340064,75482880,39155507842,1073741961,4294967449,385348734793,14475292016,1222439577,30782424,37411432082],[714169497,14337664,11158600]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,19,31,47,78,233,2585,183673,10711709}:Finset ℕ)) pp rp right wr qs 6 [[10840617,49886273,1073741961,4294967449,98715138321,8722486616]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_9 (mem : p∈([54116663,55855531,55855951,55866413,56327441,107387701,107393851,108240527,111711059,112655329,112668649,112668859,112720967,112721149,223506343]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[31,61,127,1951,3967,7873,7933,8191,15607,16381,31231,62983,63487,131071,253951,262111,499423,499711,507901,524221,524287,1015423,1048447,1048573,2031103,2096893,4194271,7995391,8126401,8126431,15990781,16121887,16248823,16777183,31981567,32243773,32505727,33292033,33548287,33554167,63926143,63963007,64502791,65011447,66572383,67108351,127926013,128958847,129006853,216466651,223465651,255852511,260045791,446847607,511705021,532610821,536866807,901242631,1073733343,2046816223,2147477503,2147483647,4261412863,8321465311,8588877823,16642930621]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({2,3,5,7,13,17,47,71,233,19646,90831,1497461,40941595}:Finset ℕ)) pp rp right wr qs 7 [[524305,39578681,35060794019963,120893448,514855296178,968347116730,20614205641,0x7010f45add8a,2105767580089,281474976773602,2367812874729,30059108104,24664704776,7237228016],[73211760,59096960,2147483849,19098352]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,31,47,1130,51493,340039,19889319}:Finset ℕ)) pp rp right wr qs 7 [[129025,642065,274877927538,5932247453930,233811784025,4294967296,471488816,4482131129,67108864]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,23,233,33189,3402839,12658226,20095085}:Finset ℕ)) pp rp right wr qs 7 [[129025,642065,9886849579115,289262555250,0xc23bd505a9523,644704480681,6113463456,549755814313,4294967296,2625298568,763089676474,1269839982802,100784520,70396400],[54082256,125954576530,1437229217,2381100217,25736400,1889113273,16777216,7734904]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,19,31,233,1635702912987,53086352924447005,2614170223119615938,3480598070348432327}:Finset ℕ)) pp rp right wr qs 7 [[128001,623633,4468251690,83591257,966080,2199024971851,0x4413b141c3464,7144401396871507,822031405457,16004233992,772234913169,13788477240,4294967296,195176321138],[340385353874,696521222306,83199476433061076,0x207b8d9d82c4e990d,0x647aab01930589d35,3146976834025,32567241584,402274894149074,4125437172201,5704889453041,49160147736,32517850872,580383744401,6075085784],[494154476945,4294967296,4000194928,26992332292410,55249832036738,494287525265,4294967296,4001124880,1583554960,26989912965474,236737004945,2062930224,1583391248,1095030776],[1073741824,6288175962410,46525746481,420421088,435724648,36610922801,320140640,342946080,48679896,809359403194,1250399778002,12053338345,107093456,84593888],[56307488,2147483833,19482784,100754673810,970806433,1567908025,14343808,1204722873,10601360,6432088,148013161,1676544,1260472]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,6,7,11,13}:Finset ℕ)) pp rp right wr qs 7 [[84993,50595850,2443359216,6912]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,29,41,47,71,1189,7285,8647,9241,840931,1841811}:Finset ℕ)) pp rp right wr qs 7 [[33554489,28131149500539,7244244460009,132711224312,507013651634,1099511653562,857209056064994,0x40000000101ea,33026436894209,324712083720,80364943384,0xa7074affe01,107153018832,123507504],[67108864,2147483849,16777216]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,10,31,37,233,1147,1381,1631,4143}:Finset ℕ)) pp rp right wr qs 7 [[22358073,107239497,137438953777,4294967296]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,17,19,31,113,233,1705535,2699821,21039809,22730082}:Finset ℕ)) pp rp right wr qs 7 [[524305,33554489,128152649,94109061226,582518466722,94188197504517332,7594769008,7783628445994,59209038129,589592896,73888768361,646802200,41381676337,380602960],[403650104,40982216,1270223033,11645712]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,23,31,47,3809377,309297338,333738715,457707291}:Finset ℕ)) pp rp right wr qs 7 [[129025,642065,274877927538,7439242662122,1700289253793,964043361810922,0x61632435cfdf2,21707944224249,31850424478217,274877906944,130116691632,8796093022713,68719476736,640425432],[4548970681,67108864]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,47,9241,263606,2309263,13474435,4564342443}:Finset ℕ)) pp rp right wr qs 7 [[84993,50595850,205117739146,2516334753,0xcd7e852a50a,478146271561,0x91b756437aedcb,584839027815898,7176441872873,98098158728,68719476736,3125582348777,42665176256,32183185944],[137438953841,1073741824,3568837817,62508760,6904]] (by decide +kernel)
  · exact check_fields (Wits:=({3,7,11,13,29,31,47,154,233,1531,2697,1106521,23900441}:Finset ℕ)) pp rp right wr qs 7 [[83969,49940490,5278410810,6768333850842,549755814297,752290411953,7725975280,565205656,475424,6792]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,19,31,47,161590465,13573276431338,32580301553849,71930784910611}:Finset ℕ)) pp rp right wr qs 7 [[83969,49940490,5181155386,61201407824011,6740716952041,90427547392,0xd1d9566890a,274234537233,2199023256041,23687857096,1099486528,1099511655626,12738398425,17198078193],[162870216,67108864,462616,6784]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,47,71,2737,11622,81437,152515}:Finset ℕ)) pp rp right wr qs 7 [[82945,47843338,1073749018,80084033,8796095660139,397962924162,25382460625,0xa1e326aa13a,137438953793,1142587432,871955752,3111362004178,6330072341770,77250102585],[839425624,471116960,230705152,627223713,1329000633,13081344,7244920,128752,6368]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,23,31,233,1534,211265,594849,34981177}:Finset ℕ)) pp rp right wr qs 7 [[82945,47843338,1073749018,77633601,8796095660139,274877927554,3867944097,31649733981506,468446487913,1208746937793,13022404424,3510818560,622892050618,8589934801],[84263392,44291312,536871073,7695232,5825288,128192,6368]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,41,47,71,6387599703,9397870570,14762755241,80382872689}:Finset ℕ)) pp rp right wr qs 7 [[126977,606225,347826164771,7416716338,312262415522,9315777721,597878238585,8070787776,31297128,24783457374331,50206090481819,8589934785,118163296,1267367567546],[69383579897,95748053273,1073741824,2418911773954,21319094537,190152104,165886056,29344432,36622249778355,46251818246331,490229228738,4694352073,46935992,36416736],[3266325705,30096400,25393048,2822897857,25517240,19565584,14343896,25221177,56369225,128127065,134217833,1538000,34711625,365800]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_10 (mem : p∈([225309803,225337267,225442303,429551623,429576233,446927293,450620491,450674591,859150801,901240981,901242631,1731834941,1731844799]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[31,61,127,1951,7873,8191,15607,16381,31231,62983,63487,131071,253951,262111,499423,499711,507901,524287,1048447,1048573,2096893,4194271,7995391,8126431,15990781,16777183,31981567,33292033,33548287,63926143,63963007,66572383,67108351,127926013,536866807,901239211,901240981,1803538423,2046816223,2046820351,2147477503,2147483647,3604963927,4093140991,4261412863,6873206407]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({3,7,11,13,23,31,47,231,233,619,1081,3029,19189}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,1099511641266,46172006081,738122100505,1099511628105,21360846240,268435456,6912]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,13,17,19,103,33601,3327005,4888586,19341413,382144173}:Finset ℕ)) pp rp right wr qs 6 [[41985,12485642,1321439274,0x4000000015d33b,7734797932361,4398046511104,9750813028697,273105304008,68719476736,476400,6792]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,13,17,31,47,9241,460790,24471517,271140181,21995645667}:Finset ℕ)) pp rp right wr qs 6 [[41473,11961354,268438042,38800433,1099512192091,68719485554,1907340937,303334637451979,0xfcc70e65d32a,6295107179337,319378627296,108185831512,103261683969,2584298744],[1583845144,153698085530,4294967465,81872648,43621768,268435593,7667968,5809656,128184,6368]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,31,93,131,917}:Finset ℕ)) pp rp right wr qs 6 [[16777257,30537196138,1321352329,274877906944,68719486610,78518954138,1981577889,44718392,23679616,19168792]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,17,19,31,233,1381,1463,1581,7247,63809105,670354747}:Finset ℕ)) pp rp right wr qs 6 [[10948137,51040825,1271035529,4398046525642,1909898560329,56002746176,1834388904]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,19,233,3089,9241,602202713,951529382,6112880735,21932524713}:Finset ℕ)) pp rp right wr qs 6 [[64001,312337,1177061922,51166793,67108953,1424920,274878272571,48812597858,104625578626,79514944,378201976474,0x2978b9a7b65343,0xdfed95f3594a,5450860987233],[107563335464,68719476736,4398046511457,70683864048,51220099304,107619440,1128759449,22332168,88329305,2064904,1468056]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,19,31,47,71,9241,623551918,1025179415,5182861621,5995015581}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,72894259834,268435456,70368745042611,1947269739202,68719476937,0x36029239f55323,0xf57cb1a3c8,6564507277137,184668880008,68719476736,1073741824,18457848017],[355120832,268435456,6904]] (by decide +kernel)
  · exact check_fields (Wits:=({3,7,11,13,29,31,47,233,1531,6061,123422,728100069,87448608751}:Finset ℕ)) pp rp right wr qs 6 [[41985,12485642,1319768106,1870704555186,1514181365577,40942764384,650139040,475504,6792]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,31,71,497,1381,1483,4143,7415,9241,286471}:Finset ℕ)) pp rp right wr qs 6 [[11179561,53631033,80735671521,2567577108297,5172480607081,107042546376]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,31,47,467,991,5293310,10726651,14102921,2223850731}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,72939250298,268435456,70368745042611,1968907334338,68719476937,0xf57cb1a3c8,1073741824,18581729489,358060176,268435456,6904]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,13,17,47,53,991,5406,9241,244777,1152487,4580902315}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,51301720698,1259025545,3602132712650,261668496625,0x84fa1ca05332,3588220936521,98098158728,68719476736,68719477001,1073741824,1785569945,62599208],[6904]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,17,19,23,31,233,3479270,5001009,305505527,76070676703}:Finset ℕ)) pp rp right wr qs 6 [[262161,16777257,4294972986,1873714825,0xe239646fb8cb,0x9b034cfbee2,0xc588445cd61,482778411256,4294967296,1176343384,915530616,1287984]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,17,19,31,71,233,1381,1955,6479,42406,116778741}:Finset ℕ)) pp rp right wr qs 6 [[262161,16777257,67008057,31412822618,0x462f27040fb8dc,126339463393,650673064688,166877993217,296070244625,5345853616,78105504513,1964786112,1622249808,941284505],[16777216]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_11 (mem : p∈([1787709169]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[3,7,11,13,23,31,41,43,47,61,83,103,127,163,167,191,223,311,331,367,383,433,487,617,643,733,751,761,823,853,991,1231,1303,1471,1523,1531,1663,1777,1783,1951,2851,3061,3301,3463,3583,3967,5701,6121,7873,7927,7933,8191,15583,16381,48991,63463,94207,131071,228223,262111,524221,524287,1048447,1048573,1685503,2013457,2096893,2624263,4194271,5978143,12050431,14141767,16777183,24097921,24100861,33292033,33554167,67108351,116916223,128861311,129860113,233803903,373139743,515445247,536866807,1073733343,2077761823,2147483647,3575418337,4261412863,5970235903,8312046097,8522758417,16624123903,114413386783,263907964927,478830393343]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact check_fields (Wits:=({2,3,5,7,11,13,17,19,29,31,34815500188969524500293489236255314,330020723544605627851222622546846511,12725789119912504737871520963863536946505,45811568967167551051801963403293050738733}:Finset ℕ)) pp lp left wl qs 7 [[1049602,68803889164,0x5d1420305080c17,658551034,8389017,89736,52448,0x800a111e305d,30185905315,430214370,1073794330,3337014602,12180637185,0x676a1474f62ba],[1320443273016,274877906944,44946857,67580337,634872,83496,5228873,7241081,8389017,76384,16384,16384,426683981644925,1015589154],[11601305,17532329,152952,8389017,72536,16384,287609114,2736417,3424585,30976,21016,12496,12184,6176],[4096,4624,19673130,1344679592036,0x7e34a84f182a4c87,0x62e96a84c84f5,25384118819084,5574020490,93939097,0xaea413e7aedcc,0xe9501f1624382f9ee,0x3ae1e0d97264478d1627,0x19713e33a54684f9d324f,0x118965ebddbb362bc],[0x3a5c0983eb766c3,0x505e2b768bb6ecb,0xeb225f52376da,274877906944,274877906944,180255419280,187822549144,0x97894b90b76da,168076271832,176182854744,124302450464,0x5665aeccd6eca,0xd67bc0a86d9,112631390584],[88316318672,0xa695067d2d9,84803748968,70242734976,0x505431d3ab4e951a13e77,0x1b4ca979962bd6ab4e96,0xf75b4523d9b15eac,0x33437b4c6b362bb,0xd812a07db66c2,48544454730441,0x8000000002f1,1158666828672,334615438560,19433828503241],[222655697768,143093257168,0x2830ddb78b966c3,0x63107cd9b72ca,132137566216,103128999632,102533294456,82008863520,0x40000000172ca,78084219200,68719476736,68719476736,96792032608083627,0x40000000162ba],[0xb89777fd6c1,126493175640,75799947384,8354940962497,68719476736,52166564984,0x8acd1a5559b15eb4,79509916325470907,842754824300226,7417733376713,64839771704,56793360688,5360410062537,45906186576],[41184861136,0x16945bdd4b566c3,877046030101194,7506768381649,55946829624,50742293888,6739128660689,49852504376,47761887224,5191859588809,43819927944,39990839912,472278074483386,613242064430786],[5217683341001,44055487288,40186938336,31061480112,604782451320514,5089775187657,42519089936,39275566344,31318514528,0xa1bb3226af568b,0x270fdd816b15eab,44109683022529,0x905bc7602bc17ef3,0x20e763b7b6182fa],[0x66581ac1ef301,17592186044416,0xa3dafdb1368,789455014981377,7123381304592,5560077720136,21120764380865,274877906944,111016406816,3390528998073,4354450270913,36750984296,27269333744,351583546072746],[3343333535417,4286452837057,4624868651721,38694974040,26926934696,0x6ddead3cab4e93,281474976800426,2442223668921,24530101272,20374198240,2172958493353,2199023256249,21109334200,16807470760],[1559589781161,13557958288,1443407723177,12443446648,11699335896,0x1000000053a5427c,4416183472,4405814480,4266563696,4149604448,482312844937,3772642056,3760517656,431720898193],[3144790280,3218042512,0x2000000284e9b223d,324088033897,4171310696,0x882c98d51a13a6c,6883543877894771,70368744264322,557043153569,4753258152,4294967296,3633402744,3216617160,354235523713],[2929539480,2323173320,2145429080,19578249626226,168314799745,1239139128,1115938144,143252547201,1073741824,1073741824,0x15a7be826cb95223d,0x3f4f9f6cd972a44,0xd5462379b2e53,566618957417],[1378504123041,13119333056,2947943120,2347958192,22734478325338,1894330072,1701778840,1073741824,1073741824,0x10000001427ce9b2e56,0x298b53a284f9d365d,29699748348530,269310823041,2108426816],[1774993312,0xc65e758a13e73,30674417042042,1847945992,1846127912,1619410608,1618014232,25185149862522,1483264800,1482093256,1332346136,1331400792,17767725613682,151344218753],[1103145600,1073741824,0x80dc345a13e73,19089243325050,1096962424,1096321520,1073741824,1073741824,17592186126970,1073741824,1073741824,1030890488,1038880904,0x714f7ea9d365b],[0xff38bab4272,137438954113,1073741824,1038880904,0x7f68b81a13e73,17592186126970,1073741824,1073741824,1030890488,1038880904,1014984168,766500896,793776336,0x236db3e4d972644],[0x67a445c9b2e4b,17592186123866,1080317504,1076375032,971799080,983130592,0x9bc68e3365a,684385072,727111888,606096528,645434360,0x4c78b569b2e4b,0xa8f6f61365a,749994048],[782467384,660773312,693262264,65869340249,511711328,488862808,0x174ee4d1a2c4870a0e,0x8d1204c6890e14,6577015822882,566792886897,7313313952,0x92916193652,107160917609,123166489201],[1052466968,679599400,34359738913,106046115425,1073741824,29929427505,4398046589522,34795986529,296899600,268435456,169610808,0x4fdbf963c68b121d,4433795821090,105636042337],[137438954105,1030890488,268435456,545818613324331,4764706615866,39476520545,348443984,319675360,566799696996923,4576454849106,40662643297,352434192,305845888,38443969121],[326431832,291214608,266951800,24503841337,185718312,24474027577,186389192,160525480,16071463457,182452400,0xeb780c8f1a2b,16606575161,119539408,17393007161],[127400904,114762336,98122552,105395920,1099511697946,8589935137,81358880,70362816,8473575969,67108864,8589935145,67108864,57694440,35661642135011],[53861230773739,0x3a59a3c58705fc,0x5d4784c68b0e0c,2425712613914,268435456,169782704,125652480,98180064,105452784,8589935129,67108864,66231216,57718296,3159305753],[22376376,23832096,62834054989307,659022220810,5371140633,41956792,39943720,3790886425,27968120,28596472,16777216,35184380673523,35590758532603,325020748298],[2386408977,20546776,2773499417,20994104,2147484177,17063808,18292888,2172250633,16777216,16107656,12913712,108674473,177586633,1819208],[4295019914,44934553,14864671146,25395520962,30648101322,328124881,2849208,2045232,263987665,2243408,1008424,52976041,561696,14224793],[20555177,178840,16973225,144816,18278095303988,273106256235,3617770898,33582489,8601787818,100878777,905208,574520,39780777,387320],[16810393,28034473,262144,24962473,222616,1420217746,12849561,18208169,156400,119864,8389017,86400,91176,17593048020292],[1111805298,10669465,123888,97424,1258081682,11181465,120944,104376,8389017,76568,81928,6665585,60736,60248],[6445223142572,1021881546,348207561,536871401,5251352,8389017,89872,0x9eaad5894f4,17593048150316,1557450122,14972313,24089001,219744,18576809],[163200,1369886090,12327321,17340841,148240,115000,9227673,97200,86192,5822825,55408,6057321,55608,46576],[563917098,36328,39112,23104,2186505,20864,2097393,18336,268473610,2346281,16832,16384,2097449,16384],[14576,985241,187201738,247503090,2097457,16984,16384,13936,104096938,791753,7496,7352,4576,254081],[2304,43456648060981,3759812683,8592831587,146561130,62751932595,2889142682,4295021986,41734569,434024,321944,214208,5970233,8389017],[79008,39336,12544,692401,7032,4096,431209,4096,2320,4498403403,8592834659,2107171428484,229009586,274634962],[2974001,27752,18992,268475698,2097465,18096,16384,1257681,11736,1155305,8320,7096,604337,5560],[4096,59528322,4096,3464,2520,63531409748053,271457,67131538,524465,4512,4096,6260014195,3072,474241],[524465,4104,458913,519345,4096,1672,278657,2568,2120,157793,2064,3911203955,1728,270465],[2400,2072,792,131169,1192,664,36905,9970746,108617,131169,1272,760,32809,392],[296,15385,160]] (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem batch8_12 (mem : p∈([1802478311,1802698361,3436403357,3463690423,3575418337,3604956629,6872825969,7149577403,13745612603,13746412397,13746412807,28610672347,57196619267,115372695029]:List ℕ)) : False := by
  have lp:=fun q h=>ord q (Finset.mem_union_left R h)
  have rp:=fun q h=>ord q (Finset.mem_union_right L h)
  let qs : Array ℕ := #[31,61,127,3967,7873,7933,8191,16381,31231,62983,63463,63487,126943,131071,253951,262111,507901,524221,524287,1048447,1048573,2031103,2096893,4194271,7995391,8126431,16121887,16248703,16248823,16252861,16777183,31981567,32243773,32505727,33292033,33548287,33554167,65011447,66572383,67108351,129006853,255852511,511705021,1073733343,2147483647,4261412863,8522758417,8588877823,16374560767,17042530303,28598309611,33285865471,137422045183,266286399487,528412073983]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_fields (Wits:=({3,5,7,11,13,31,47,65,233,987,2953,7223,32483}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,1227996413634,781924266825,372814001912,424018200,6912]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,13,31,47,101,110,33601,90799,16938753,860283479713}:Finset ℕ)) pp rp right wr qs 6 [[41985,12485642,1319768114,1900802653890,4902793169249,18091558460801,387096165824,665131424,475512,6792]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,17,29,31,47,223,1122,4465,1376369,685355489}:Finset ℕ)) pp rp right wr qs 6 [[16777265,68719486610,274877917338,68719476977,467367251107682,0x650daddcd7a1,2163060542896,157769311336,1073741824,1272180401,28245120]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,17,19,31,113,229,712747,1811051,542331654,627754265}:Finset ℕ)) pp rp right wr qs 6 [[262161,16777265,66661945,30261191786,70368745342139,310014507174171,168492143905,873253891712,168455947569,4294967296,1227738424,17179869465,268435456,268435456],[892436129,16777216]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,19,31,233,133331,350383098,1996133135,11334581993}:Finset ℕ)) pp rp right wr qs 6 [[64001,312337,1177095202,51168841,67108969,1425000,274878338619,48830391410,104707400834,79708832,379058533026,0x701a26f51678a,38109658195353,826483270896],[587745792208,107903624,1129246881,22344376,88332905,2065008,1468112]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,31,47,155,233,466,6721,9241,194061}:Finset ℕ)) pp rp right wr qs 6 [[42497,12649482,1206055616194,449029218121,77092717680978,436242364200,38881343520,413382056,6912]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,10,13,31,59,73,93,511,767}:Finset ℕ)) pp rp right wr qs 6 [[16777265,30536148090,84558619786,360165288960,182161967032,68719487130,78514400418,1981392049,44712336,23677912,19167672]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,19,31,3931,864998024941798,398484022528185085,399146723012003057,2453589177057156228459}:Finset ℕ)) pp rp right wr qs 6 [[64513,320529,1099512224875,55251575922,8925576144003,1099511645370,0x9c41ba9d122,0x5465f579fe572,51870212813201,1181435352928,452007581464,2880896328,268435456,0x4000001142f32bd],[281474977907443,0xb501ef3c90a,303320524774242,9995964095849,0xeb4a94af991,274877906944,94602300472,0x29ddb056d6d95b,295145691994978,9531935095657,0xda1da014191,256041646040,91369322960,281474976734570],[71575768440,68182067336,51781180368,92779767585,3151853760,1424864304,0x6759fdd13ceb,0x9b0a8ff3c4f3,4398046531346,1276328376,1225494392,688284624,739913616,0x98a7bc53cb13],[43157741353,804770792,46731119929,845114848,726984600,414206200,1321289762058,23568805137,341882008,293627960,18494366481,268435456,268435456,38994464],[1309433505,27059832,23305266306,475003025,898249377,16777216,627368097,11479432,6114680]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,31,47,93,329,20897,104485}:Finset ℕ)) pp rp right wr qs 6 [[16777265,68719486610,274877917338,668841647136,274877906944,1321447601,29825152]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,11,19,55,133,223,669,7247,18719,135656593}:Finset ℕ)) pp rp right wr qs 6 [[11183665,53674041,5296441794401,6895903702952]] (by decide +kernel)
  · exact check_fields (Wits:=({3,5,7,17,31,223,527,677,1381,1561,3385,4143}:Finset ℕ)) pp rp right wr qs 6 [[11180081,53632057,82874669849,5058571808609,2280221093616]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,113,233,3107437001501,441309676651233,168221256150819245,495440142648953566}:Finset ℕ)) pp rp right wr qs 6 [[62977,300561,35500787739,1149340714,4294974034,67108969,1649664,1173176,274878339131,1784916023907,1578530449,5357388961,281474977973979,0xc452600cd1a],[1264840457376,4755444144,1427955824,1073741824,115261975186,20905561139875,5078157475525820,0x40000004d246d4,626376412645123,12015781280,10173108464,650646757209,11531093864,93515420449],[2674255800,93507986225,1578395728,1073741824,1284328015618,22844540185,411700960,355035568,17831794969,310897184,334079200,35372934314171,831283903714,14931481329],[1099511646490,17179869473,268435456,268435456,232210632,9453762289,162630480,147275816,99444184,2178193081,37876064,683386529,12235360,70287977],[1579616,1366992,9005105,17652793,424856,16777273,266680]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,13,17,31,113,9241,9294709964466,58044685308342895,665231586184057673,35838790642847382827}:Finset ℕ)) pp rp right wr qs 6 [[64513,320529,1099512224875,55242826866,8922006791299,1099511645370,0x9796afb5122,0x1144f52d6dd6d95c,0x40000000006daa,4661774356512,4227296591864,824963552337258,350838585912,228675539336],[101877935320,68719476736,2756517840,268435456,0x4000001142f32bd,281474977907443,0xaffc3afc90a,0xbdcdaf065b62,4496353019753,84822378704,59902496296,0x75baccc1595a,0xba410bfd5b62,4400002798953],[82637599888,58589790368,2974210625385,52427667272,91532791585,3061183768,1406037416,0x66eea5d13ceb,0x9a197c13c4f3,4398046531346,1257475392,1211541712,682764392,734804320],[0x97bdffd3cb13,42818562345,797234176,46412648249,838455928,722051712,412200600,1317296456970,23487521553,340514504,292618664,18444279057,268435456,268435456],[38976616,1309182113,27052952,23303169154,474947729,898101409,16777216,627295905,11477880,6114240]] (by decide +kernel)
  · exact check_fields (Wits:=({2,3,5,7,11,13,31,47,1531,77221,2188745,5427002,153640443}:Finset ℕ)) pp rp right wr qs 6 [[41985,12485642,1319800882,1912824446658,70368744178049,19879605297680,671177336,475520,6792]] (by decide +kernel)

end

theorem excluded4 {p C D i j : ℕ} {L R : Finset ℕ} (mem : p∈([5,17,19,37,79,149,257,293,631,1171,1181,1229,1231,1283,2341,2441,2459,2521,4703,4721,9439,9833,18731,39019,39023,75503,75511,78049,80671,149839,157327,161323,314597,314651,599359,604073,604249,624271,645367,1258597,1258601,2416399,2517197,4833397,4833991,5162221,5162923,9589693,9666779,19331153,20137547,20651681,38667113,39953299,77314697,79906597,618517573,618673793,2577607891,4948140577]:List ℕ)) (pp : p.Prime)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p)
    (left : C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q)) (right : D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q))
    (wl : |(∏q∈L,(1+1/(q:ℚ)))-((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000)
    (wr : |(∏q∈R,(1+1/(q:ℚ)))-(5/4:ℚ)*((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000) : False := by
  let g0 : List ℕ := [5,17]
  let g1 : List ℕ := [19,37,79,149,257,293,631,1171]
  let g2 : List ℕ := [1181,1229,1231,1283,2341,2441,2459,2521,4703,4721]
  let g3 : List ℕ := [9439,9833,18731,39019,39023,75503,75511,78049]
  let g4 : List ℕ := [80671,149839,157327,161323,314597,314651,599359,604073,604249,624271]
  let g5 : List ℕ := [645367,1258597,1258601,2416399,2517197,4833397,4833991,5162221,5162923,9589693,9666779]
  let g6 : List ℕ := [19331153,20137547,20651681,38667113,39953299,77314697,79906597,618517573,618673793]
  let g7 : List ℕ := [2577607891,4948140577]
  have split (A B : List ℕ) (h : p∈A++B) : p∈A ∨ p∈B := List.mem_append.mp h
  rcases split g0 (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7) mem with h|mem
  · exact batch4_0 pp ord left right wl wr h
  rcases split g1 (g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7) mem with h|mem
  · exact batch4_1 pp ord left right wl wr h
  rcases split g2 (g3 ++ g4 ++ g5 ++ g6 ++ g7) mem with h|mem
  · exact batch4_2 pp ord left right wl wr h
  rcases split g3 (g4 ++ g5 ++ g6 ++ g7) mem with h|mem
  · exact batch4_3 pp ord left right wl wr h
  rcases split g4 (g5 ++ g6 ++ g7) mem with h|mem
  · exact batch4_4 pp ord left right wl wr h
  rcases split g5 (g6 ++ g7) mem with h|mem
  · exact batch4_5 pp ord left right wl wr h
  rcases split g6 (g7) mem with h|mem
  · exact batch4_6 pp ord left right wl wr h
  exact batch4_7 pp ord left right wl wr mem

theorem excluded8 {p C D i j : ℕ} {L R : Finset ℕ} (mem : p∈([7,13,53,103,107,109,431,827,853,1721,1723,1733,3413,3467,6607,6823,6949,13109,13219,13759,27277,27283,54547,55009,55147,55469,109141,109147,109159,209717,209719,209743,211369,218227,220057,419483,443609,838969,845623,872747,872749,873083,873121,1677727,1677941,1690933,1691141,1691243,1745479,1745489,1745501,1760233,1760309,1760449,1774433,3355453,3355853,3355873,3382277,3382297,3382517,3490957,3491651,3492287,3492487,3520483,3520607,3520901,3548851,3548863,3549101,6710887,6711713,6712129,6764981,6765019,6981967,6982009,6985009,7040933,7041817,13421917,13423451,13424231,13527457,13963853,13963909,14081861,14083621,14195417,26843623,26848513,27054913,27927919,27927983,28163777,28180183,53694107,53697079,54116663,55855531,55855951,55866413,56327441,107387701,107393851,108240527,111711059,112655329,112668649,112668859,112720967,112721149,223506343,225309803,225337267,225442303,429551623,429576233,446927293,450620491,450674591,859150801,901240981,901242631,1731834941,1731844799,1787709169,1802478311,1802698361,3436403357,3463690423,3575418337,3604956629,6872825969,7149577403,13745612603,13746412397,13746412807,28610672347,57196619267,115372695029]:List ℕ)) (pp : p.Prime)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p)
    (left : C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q)) (right : D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q))
    (wl : |(∏q∈L,(1+1/(q:ℚ)))-((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000)
    (wr : |(∏q∈R,(1+1/(q:ℚ)))-(5/8:ℚ)*((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000) : False := by
  let g0 : List ℕ := [7,13,53,103,107,109,431,827,853,1721,1723,1733,3413,3467,6607]
  let g1 : List ℕ := [6823,6949,13109,13219,13759]
  let g2 : List ℕ := [27277]
  let g3 : List ℕ := [27283,54547,55009,55147,55469,109141]
  let g4 : List ℕ := [109147,109159,209717,209719,209743,211369,218227,220057,419483,443609,838969,845623,872747,872749]
  let g5 : List ℕ := [873083,873121,1677727,1677941,1690933,1691141,1691243,1745479,1745489,1745501,1760233,1760309,1760449]
  let g6 : List ℕ := [1774433,3355453,3355853,3355873,3382277,3382297,3382517,3490957,3491651,3492287,3492487,3520483,3520607,3520901,3548851]
  let g7 : List ℕ := [3548863,3549101,6710887,6711713,6712129,6764981,6765019,6981967,6982009,6985009,7040933,7041817,13421917,13423451,13424231]
  let g8 : List ℕ := [13527457,13963853,13963909,14081861,14083621,14195417,26843623,26848513,27054913,27927919,27927983,28163777,28180183,53694107,53697079]
  let g9 : List ℕ := [54116663,55855531,55855951,55866413,56327441,107387701,107393851,108240527,111711059,112655329,112668649,112668859,112720967,112721149,223506343]
  let g10 : List ℕ := [225309803,225337267,225442303,429551623,429576233,446927293,450620491,450674591,859150801,901240981,901242631,1731834941,1731844799]
  let g11 : List ℕ := [1787709169]
  let g12 : List ℕ := [1802478311,1802698361,3436403357,3463690423,3575418337,3604956629,6872825969,7149577403,13745612603,13746412397,13746412807,28610672347,57196619267,115372695029]
  have split (A B : List ℕ) (h : p∈A++B) : p∈A ∨ p∈B := List.mem_append.mp h
  rcases split g0 (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_0 pp ord left right wl wr h
  rcases split g1 (g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_1 pp ord left right wl wr h
  rcases split g2 (g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_2 pp ord left right wl wr h
  rcases split g3 (g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_3 pp ord left right wl wr h
  rcases split g4 (g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_4 pp ord left right wl wr h
  rcases split g5 (g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_5 pp ord left right wl wr h
  rcases split g6 (g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_6 pp ord left right wl wr h
  rcases split g7 (g8 ++ g9 ++ g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_7 pp ord left right wl wr h
  rcases split g8 (g9 ++ g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_8 pp ord left right wl wr h
  rcases split g9 (g10 ++ g11 ++ g12) mem with h|mem
  · exact batch8_9 pp ord left right wl wr h
  rcases split g10 (g11 ++ g12) mem with h|mem
  · exact batch8_10 pp ord left right wl wr h
  rcases split g11 (g12) mem with h|mem
  · exact batch8_11 pp ord left right wl wr h
  exact batch8_12 pp ord left right wl wr mem


end OMA.PrimeGridCases

namespace OMA.ResidualGaussian
open Finset
private theorem square_disjoint_gaps {L R : Finset ℕ} {U V b h : ℕ} (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : U*(∏q∈L,(q+1))=2^b*(∏q∈L,q)) (req : V*(∏q∈R,(q+1))=2^h*(∏q∈R,q))
    (t : ℚ) (c : t=5/4 ∨ t=5/8) (low : (t-1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R)
    (high : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R≤(t+1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L) : False := by
  rcases c with rfl|rfl
  · have nz : 0 ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L := Finset.prod_nonneg (fun q _=>by positivity)
    apply OMA.GaussianWideProject.ratio4 dis lp rp leq req
    · exact (mul_le_mul_of_nonneg_right (by norm_num : (5/4-1/1000000000000:ℚ)≤5/4-1/1000000000000000) nz).trans low
    · exact high.trans (mul_le_mul_of_nonneg_right (by norm_num : (5/4+1/1000000000000000:ℚ)≤5/4+1/1000000000000) nz)
  · exact OMA.GaussianWideProject.ratio8 dis lp rp leq req low high

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1400000 in
theorem full_square_impossible {m l s d e i : ℕ} {L R : Finset ℕ}
    (idx : m=2*l+1) (big : 80≤l) (span : 32*d^2≤2^l) (od : Odd d)
    (gx : 5*d<2^s) (ux : 2^s<10*d) (ed : e∣d) (one : 1<e) (lt : e<d)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*d*2^Nat.log 2 e) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) {p : ℕ} (pp : p.Prime) (dp : d=p^2) : False := by
  exact no_prime_square_late @square_disjoint_gaps @OMA.GaussianWideProject.grid4 @OMA.GaussianWideProject.grid8
    @OMA.PrimeGridCases.excluded4 @OMA.PrimeGridCases.excluded8 idx big span od gx ux ed one lt ix
    disc dis ord left right pp dp

theorem all_prime_square_bounds {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let d:=(D/N.gcd D)/5
     let cut:=max 80 (Nat.clog 2 (32*d^2))
     ∀m l (P : Finset ℕ), m=2*l+1 → (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) →
       ∀p,p.Prime → d=p^2 →
       2*m≤4*cut-2 ∧
       (P.filter (fun r=>r∣1+2^(2*m) ∧ r%3=1 ∧ ∃q∈P,ordCompl[2] (1+q)∈P ∧
         32∣1+q ∧ 1+r=2*q)).card≤(4*cut-2)/10) := by
  obtain ⟨T,cert,model⟩:=fixed_split_only oc cu
  refine ⟨T,cert,?_⟩
  intro N D d cut m l P idx pr flat p pp dp
  have cap : 2*m≤4*cut-2 := by
    by_contra! high
    have lim : cut≤l := by omega
    have big : 80≤l := (le_max_left ..).trans lim
    have span : 32*d^2≤2^l := (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans lim))
    obtain ⟨od,_,gx,ux,L,R,e,i,_,dis,ord,ed,one,lt,ix,disc,left,right⟩:=
      model m l P idx ⟨by omega,span⟩ pr flat
    exact full_square_impossible idx big span od gx ux ed one lt ix disc dis ord left right pp dp
  have card:=direct_card_ten (by omega : 0<2*m) (fun q h=>(pr q h).1)
  exact ⟨cap,by omega⟩

end OMA.ResidualGaussian

namespace OMA.ResidualGaussian
open Finset
theorem abundance_of_eq {F k d : ℕ} {P : Finset ℕ} (pr : ∀q∈P,q.Prime)
    (eq : F*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    (F:ℚ)*(∏q∈P,(1+1/(q:ℚ)))=2^k*d := by
  rw [OMA.LayerBudget.abundance pr, ←mul_div_assoc]
  apply (div_eq_iff (by exact_mod_cast (Finset.prod_pos (fun q h=>(pr q h).pos)).ne' : ((∏q∈P,q : ℕ):ℚ)≠0)).mpr
  exact_mod_cast eq

end OMA.ResidualGaussian

/- Every pure ordinary forest avoiding 3 and 5 has one of 42 possible prefixes at 655. -/
namespace OMA.GaussianPair
open Finset


private theorem pool_closed : ∀q∈Finset.range 656,q.Prime → q≠2 → q≠3 → q≠5 →
    (∀r∈(q+1).primeFactors,r≠2 → r∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ) ∧ ¬r*r∣q+1) → q∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem all_prefixes : ∀P∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ).powerset,
    (∀q∈P,∀r∈(q+1).primeFactors,r≠2 → r∈P) →
    (∀r∈P,∀q∈P,∀s∈P,r∣q+1 → r∣s+1 → q=s) → P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)) := by decide +kernel

theorem profile {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5)
    (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) :
    let P:=Q.filter (·≤655)
    P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)) ∧ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q ∧ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q ≤ (fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) P := by
  intro P
  have orig (q : ℕ) (h : q∈Q) := And.intro (pr q h).1 (pr q h).2.1
  have raw : C*1*(∏q∈Q,(q+1))=2^t*1*(∏q∈Q,q) := by simpa using flat
  obtain ⟨cl,_,un,_,_,sq,_,_⟩:=OMA.LayerBudget.Generic.facts (N:=∅) orig
    (fun r rr dvd=>(rr.not_dvd_one dvd).elim) raw
  have low (q : ℕ) (h : q∈Q) {r : ℕ} (rm : r∈(q+1).primeFactors) (n2 : r≠2) : r<q := by
    have hr:=Nat.prime_of_mem_primeFactors rm
    have two:=OMA.LayerBudget.two_mul_le hr n2 (pr q h).1 (pr q h).2.1 (Nat.dvd_of_mem_primeFactors rm)
    have:=hr.two_le
    omega
  have every (q : ℕ) : q∈P → q∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro qm
      obtain ⟨hq,le⟩:=mem_filter.mp qm
      obtain ⟨qp,n2,n3,n5⟩:=pr q hq
      apply pool_closed q (mem_range.mpr (by omega)) qp n2 n3 n5
      intro r rm r2
      have rr:=Nat.prime_of_mem_primeFactors rm
      have lt:=low q hq rm r2
      have inQ:=cl r rr r2 (by simp) q hq (Nat.dvd_of_mem_primeFactors rm)
      exact ⟨ih r lt (mem_filter.mpr ⟨inQ,by omega⟩),sq r rr r2 (by simp) q hq⟩
  have pm : P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)) := by
    apply all_prefixes P (mem_powerset.mpr every)
    · intro q h r rm n2
      obtain ⟨qm,le⟩:=mem_filter.mp h
      have lt:=low q qm rm n2
      exact mem_filter.mpr ⟨cl r (Nat.prime_of_mem_primeFactors rm) n2 (by simp) q qm (Nat.dvd_of_mem_primeFactors rm),by omega⟩
    · intro r hr q hq s hs
      have rQ: r∈Q:=filter_subset _ _ hr
      exact un r (pr r rQ).1 (pr r rQ).2.1 (by simp) q (filter_subset _ _ hq) s (filter_subset _ _ hs)
  have mono : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q := by
    apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset ..)
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have top:=OMA.MultiPrimePrefix.tail (d:=1) (B:=655) (b:=9) (by decide)
    (fun q h=>⟨(pr q h).1,(pr q h).2.1,(pr q h).1.not_dvd_one⟩)
    (by simpa using flat) (by decide) (by decide) (by decide)
  refine ⟨pm,mono,?_⟩
  norm_num [P] at top ⊢
  exact top

end OMA.GaussianPair

/- Large least prime factor makes a highly composite exceptional charge inexpensive. -/
namespace OMA.ResidualGaussian
open Finset

private theorem list_cost_le (L : List ℕ) {b : ℕ} (h : L.length<b)
    (large : ∀r∈L,b≤r) :
    (L.map (fun r:ℕ=>(r:ℚ)/(r-1:ℚ))).prod*((b:ℚ)-L.length)≤b := by
  induction L with
  | nil=>simp
  | cons r rs ih=>
    have nr := large r List.mem_cons_self
    have nb : rs.length+1<b := h
    have rr : (b:ℚ)≤r := by exact_mod_cast nr
    have hn : (rs.length:ℚ)+1<b := by exact_mod_cast nb
    have nn : (0:ℚ)≤rs.length := by positivity
    have rz : (0:ℚ)<r-1 := by linarith
    have step : ((r:ℚ)/(r-1))*((b:ℚ)-(rs.length+1))≤(b:ℚ)-rs.length := by
      rw [div_mul_eq_mul_div,div_le_iff₀ rz]
      nlinarith only [rr,show (0:ℚ)≤rs.length by positivity]
    have sub := ih (by omega) (fun p hp=>large p (List.mem_cons_of_mem _ hp))
    let a:ℚ := (rs.map (fun r:ℕ=>(r:ℚ)/(r-1:ℚ))).prod
    have ap : 0≤a := by
      dsimp [a]
      apply List.prod_nonneg
      intro v mem
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp mem
      have pl : b≤p := large p (List.mem_cons_of_mem _ hp)
      have pr : (b:ℚ)≤p := by exact_mod_cast pl
      exact div_nonneg (by positivity) (by linarith)
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc _ = a*(((r:ℚ)/(r-1))*((b:ℚ)-(rs.length+1))) := by dsimp [a];ring
         _ ≤ a*((b:ℚ)-rs.length) := mul_le_mul_of_nonneg_left step ap
         _ ≤ b := sub

theorem rough_mass_bound {d C : ℕ} (cut : 2≤C)
    (rough : ∀r∈d.primeFactors,C*d.primeFactorsList.length≤r) :
    (∏r∈d.primeFactors,((r:ℚ)/(r-1:ℚ))^(d.factorization r))≤(C:ℚ)/(C-1:ℚ) := by
  let L:=d.primeFactorsList
  have identity:=Finset.prod_list_map_count L (fun r:ℕ=>(r:ℚ)/(r-1:ℚ))
  simp only [L,Nat.toFinset_factors,Nat.primeFactorsList_count_eq] at identity
  rw [←identity]
  have cp : (0:ℚ)<C-1 := by exact_mod_cast (show 0<(C:ℤ)-1 by omega)
  rw [le_div_iff₀ cp]
  change (L.map _).prod*((C:ℚ)-1)≤C
  by_cases empty : L.length=0
  · have eq := List.length_eq_zero_iff.mp empty
    simp [eq]
  have npos : 0<L.length := by omega
  have lt : L.length<C*L.length := by nlinarith only [Nat.mul_le_mul_right L.length cut,npos]
  have step:=list_cost_le L lt (fun r hr=>rough r (List.mem_toFinset.mpr hr))
  push_cast at step
  have np : (0:ℚ)<L.length := by exact_mod_cast npos
  exact le_of_mul_le_mul_right (a:=(L.length:ℚ)) (by nlinarith only [step]) np

end OMA.ResidualGaussian

/- Product bounds for adjoining new prime-power factors to an odd core. -/
namespace OMA.ResidualGaussian
open Finset


private theorem cost_list (v : ℕ) :
    (fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) v=(v.primeFactorsList.map (fun r:ℕ=>(r:ℚ)/(r-1:ℚ))).prod := by
  have h:=Finset.prod_list_map_count v.primeFactorsList (fun r:ℕ=>(r:ℚ)/(r-1:ℚ))
  simpa only [Nat.toFinset_factors,Nat.primeFactorsList_count_eq] using h.symm

theorem extraCost_mul {v w : ℕ} (vp : 0<v) (wp : 0<w) :
    (fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) (v*w)=(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) v*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) w := by
  rw [cost_list,cost_list,cost_list]
  have p:=(Nat.perm_primeFactorsList_mul vp.ne' wp.ne').map (fun r:ℕ=>(r:ℚ)/(r-1:ℚ))
  simpa only [List.map_append,List.prod_append] using p.prod_eq

theorem unitary_cost {v : ℕ} (vp : 0<v) :
    ((∏r∈v.primeFactors,(1+r^v.factorization r):ℕ):ℚ) ≤ (v:ℚ)*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) v := by
  conv_rhs => lhs; rw [←Nat.prod_factorization_pow_eq_self vp.ne']
  push_cast
  change _ ≤ (∏r∈v.primeFactors,(r:ℚ)^v.factorization r)*(∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r))
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro r h; positivity
  · intro r h
    have two := (Nat.prime_of_mem_primeFactors h).two_le
    have rr : (2:ℚ)≤r := by exact_mod_cast two
    have exp := (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd vp.ne' (Nat.dvd_of_mem_primeFactors h)
    have rp : (0:ℚ)<r-1 := by linarith
    have one : (1:ℚ)≤r/(r-1:ℚ) := (le_div_iff₀ rp).mpr (by linarith)
    have le : (r:ℚ)≤(r:ℚ)^v.factorization r := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : (1:ℚ)≤r) exp)
    have times : (1:ℚ)+(r:ℚ)^v.factorization r ≤ (r:ℚ)^v.factorization r*((r:ℚ)/(r-1:ℚ)) := by
      rw [←mul_div_assoc,le_div_iff₀ rp]
      nlinarith only [le]
    apply times.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [pow_one] using pow_le_pow_right₀ one exp

theorem unitary_ge_core {v : ℕ} (vp : 0<v) : v≤∏r∈v.primeFactors,(1+r^v.factorization r) :=
  calc v = ∏r∈v.primeFactors,r^v.factorization r := (Nat.prod_factorization_pow_eq_self vp.ne').symm
       _ ≤ _ := Finset.prod_le_prod' (fun r _=>by omega)

end OMA.ResidualGaussian

/- A fixed forbidden interval can exclude all sufficiently sparse prime extensions of a core. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianPair

theorem inflated_interval {a X d v V : ℕ} {Q : Finset ℕ} (xp : 0<X) (vp : 0<v)
    (leV : v≤V) (odd : Odd (d*v)) (five : 5∣2^a+1) (late : 18≤a)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d*v)
    (flat : ((2^a+1)*V*X)*(∏q∈Q,(q+1))=2^(a+1)*(5*(d*v))*(∏q∈Q,q))
    {M Z : ℚ} (target : M*(X:ℚ)=10*(d:ℚ)) (under : M<4/3)
    (budget : (V:ℚ)/(v:ℚ)*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) (d*v)≤Z) :
    ∃P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)),(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P≤M ∧ 262144*M≤262145*(fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) P*Z := by
  have fact : (((2^a+1)/5)*V*X)*(∏q∈Q,(q+1))=2^(a+1)*(d*v)*(∏q∈Q,q) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc 5*(((2^a+1)/5*V*X)*(∏q∈Q,(q+1))) = ((5*((2^a+1)/5))*V*X)*(∏q∈Q,(q+1)) := by ring
         _ = _ := by rw [Nat.mul_div_cancel' five,flat];ring
  obtain ⟨A,sub,⟨K,eq⟩,bound⟩:=general_tail odd (fun q h=>⟨(ord q h).1,(ord q h).2.1,(ord q h).2.2.2⟩) fact
  change (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) A*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) (d*v) at bound
  let w:ℚ:=(V:ℚ)/(v:ℚ)
  have vz : (0:ℚ)<v := by exact_mod_cast vp
  have xz : (0:ℚ)<X := by exact_mod_cast xp
  have w1 : 1≤w := (le_div_iff₀ vz).mpr (by simpa using (show (v:ℚ)≤V by exact_mod_cast leV))
  have nz : 0≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q := Finset.prod_nonneg (fun q _=>by positivity)
  have az : 0≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) A := Finset.prod_nonneg (fun q _=>by positivity)
  have aq : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) A≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have rat:=abundance_of_eq (fun q h=>(ord q h).1) flat
  change ((((2^a+1)*V*X:ℕ):ℚ)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q)=2^(a+1)*((5*(d*v):ℕ):ℚ) at rat
  push_cast at rat
  rw [pow_succ] at rat
  have eqW : ((2:ℚ)^a+1)*(w*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q)=2^a*M := by
    apply mul_right_cancel₀ (show (v:ℚ)*X≠0 from (mul_pos vz xz).ne')
    have clear : ((2^a+1)*(w*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q))*((v:ℚ)*X)=((2^a+1)*V*X)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q := by
      dsimp only [w]
      field_simp
    rw [clear,rat]
    linear_combination -(2:ℚ)^a*v*target
  have wide : (262144:ℚ)≤2^a := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) late
  have low : w*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q≤M := by
    have pos : (0:ℚ)<2^a := by positivity
    apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith only [eqW,mul_nonneg (show 0≤w by linarith) nz]
  have lowA : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) A≤M := aq.trans ((le_mul_of_one_le_left nz w1).trans low)
  have close : 262144*M≤262145*(w*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q) := by
    have h:=mul_nonneg (sub_nonneg.mpr wide) (sub_nonneg.mpr low)
    nlinarith only [h,eqW]
  have q3 : 3∉A := by
    intro h
    have more : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) {3}≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) A := by
      apply Finset.prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr h)
      · intro q _; positivity
      · intro q _ _;exact le_add_of_nonneg_right (by positivity)
    have eq3 : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) {3}=4/3 := by norm_num
    rw [eq3] at more
    linarith
  obtain ⟨member,lo,hi⟩:=OMA.GaussianPair.profile (fun q h=>
    ⟨(ord q (sub h)).1,(ord q (sub h)).2.1,fun hh=>q3 (hh ▸ h),(ord q (sub h)).2.2.1⟩) eq
  refine ⟨_,member,lo.trans lowA,?_⟩
  have cpos : 0≤ (fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) (d*v) := by
    apply Finset.prod_nonneg
    intro r hr
    have t : (2:ℚ)≤r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le
    exact pow_nonneg (div_nonneg (by positivity) (by linarith)) _
  change w*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) (d*v)≤Z at budget
  have wp : 0≤w := by linarith
  calc 262144*M ≤ 262145*(w*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q) := close
       _ ≤ 262145*(w*((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) A*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) (d*v))) := by gcongr
       _ = 262145*((fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) A*(w*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) (d*v))) := by ring
       _ ≤ 262145*((fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) (A.filter (·≤655))*Z) := mul_le_mul_of_nonneg_left
         (mul_le_mul hi budget (mul_nonneg wp cpos) (az.trans hi)) (by norm_num)
       _ = _ := by ring

end OMA.ResidualGaussian

/- A fixed mixed squareful kernel and its prime extensions satisfy a uniform exclusion. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianPair

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem core18705625_extensions {a v V : ℕ} (ov : Odd v) (vV : v≤V)
    (size : (V:ℚ) ≤ (v:ℚ)*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) v)
    (rough : ∀r∈v.primeFactors,max 314 (40*v.primeFactorsList.length)≤r)
    {S : Finset ℕ} (ar : a%4=2) (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣18705625*v)
    (flat : (2^a+1)*(18736180*V)*(∏q∈S,(q+1))=2^(a+1)*(18705625*v)*(∏q∈S,q)) : False := by
  let T : Finset ℕ:={3,7,19,37,41,73,79,157,313}
  let N:=18736180*(∏q∈T,(q+1))
  let D:=18705625*(∏q∈T,q)
  let Q:=S\T
  have cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣18705625 ∧ q≤313 ∧
      (q∣5*18736180 ∨ ∃r∈T,q<r ∧ q∣r+1) := by decide +kernel
  let m:=2*(a/4)+1
  have am : a=2*m := by dsimp [m];omega
  have om : Odd m := ⟨_,rfl⟩
  have five : 5∣2^a+1 := by rw [am,pow_mul];simpa using om.nat_add_dvd_pow_add_pow 4 1
  have pos : 0<18705625*v := Nat.mul_pos (by decide) ov.pos
  have off (r : ℕ) (rp : r.Prime) (sm : r≤313) : ¬r∣v := by
    intro dv
    have lo := (le_max_left 314 _).trans (rough r (Nat.mem_primeFactors.mpr ⟨rp,dv,ov.pos.ne'⟩))
    omega
  have sub : T⊆S := OMA.ResidualClosure.support pos (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩) flat (fun q h=>by
    obtain ⟨qp,n2,nc,sm,step⟩:=cert q h
    refine ⟨qp,n2,fun d=>(qp.dvd_mul.mp d).elim nc (off q qp sm),?_⟩
    apply step.imp _ id
    intro dv
    exact dv.trans (by simpa only [mul_assoc] using dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right five 18736180) V))
  have norm : ((2^a+1)*V*262144)*(∏q∈Q,(q+1))=2^(a+1)*(5*(29929*v))*(∏q∈Q,q) := by
    let g:=N.gcd D
    have nx : 262144*g=N := by decide +kernel
    have dh : (5*29929)*g=D := by decide +kernel
    have gp : 0<g := by decide +kernel
    have stripped : ((2^a+1)*V*N)*(∏q∈Q,(q+1))=2^(a+1)*(D*v)*(∏q∈Q,q) := by
      rw [←Finset.prod_sdiff sub (f:=fun q:ℕ=>q+1),←Finset.prod_sdiff sub (f:=fun q:ℕ=>q)] at flat
      dsimp only [N,D,Q]
      linear_combination flat
    apply Nat.eq_of_mul_eq_mul_right gp
    rw [←nx,←dh] at stripped
    linear_combination stripped
  have n5 (q : ℕ) (h : q∈Q) : q≠5 := by
    rintro rfl
    exact (pr 5 (sdiff_subset h)).2.2 (dvd_mul_of_dvd_left (by decide : 5∣18705625) v)
  have ord (q : ℕ) (h : q∈Q) : q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣29929*v :=
    ⟨(pr q (sdiff_subset h)).1,(pr q (sdiff_subset h)).2.1,n5 q h,fun dv=>
      (pr q (sdiff_subset h)).2.2 (dv.trans (Nat.mul_dvd_mul_right (by decide : 29929∣18705625) v))⟩
  have cop : Nat.Coprime 2 ((5*(29929*v))*(∏q∈Q,q)) :=
    ((by decide : Odd 5).mul ((by decide : Odd 29929).mul ov)).coprime_two_left.mul_right
      (Nat.Coprime.prod_right (fun q h=>((ord q h).1.odd_of_ne_two (ord q h).2.1).coprime_two_left))
  have dv : 2^18∣2^(a+1)*((5*(29929*v))*(∏q∈Q,q)) := by
    rw [←mul_assoc,←norm]
    exact dvd_mul_of_dvd_left (dvd_mul_left 262144 _) _
  have lim := Nat.le_of_dvd (by positivity : 0<2^(a+1)) ((cop.pow_left 18).dvd_of_dvd_mul_right dv)
  have expo:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp lim
  let Z:ℚ:=(173/172)^2*(40/39)^2
  let M:ℚ:=149645/131072
  have vv : (fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) v≤40/39 := by
    have cut:=rough_mass_bound (d:=v) (C:=40) (by decide) (fun r h=>(le_max_right ..).trans (rough r h))
    norm_num at cut
    exact cut
  have wc : (V:ℚ)/(v:ℚ)≤(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) v := (div_le_iff₀ (by exact_mod_cast ov.pos)).mpr (by simpa only [mul_comm] using size)
  have vl : 0≤(V:ℚ)/(v:ℚ) := by positivity
  have c0 : (fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) 29929=(173/172:ℚ)^2 := by decide +kernel
  have b : (V:ℚ)/(v:ℚ)*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) (29929*v)≤Z := by
    rw [extraCost_mul (by decide) ov.pos,c0]
    unfold Z
    calc (V:ℚ)/(v:ℚ)*((173/172)^2*(fun (v : ℕ) => ∏r∈v.primeFactors,((r:ℚ)/(r-1:ℚ))^(v.factorization r)) v) ≤ ((40/39):ℚ)*((173/172)^2*(40/39)) := by
           exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vv (by norm_num : 0≤(173/172:ℚ)^2)) vl).trans
             (mul_le_mul_of_nonneg_right (wc.trans vv) (by norm_num))
         _ = (173/172:ℚ)^2*(40/39)^2 := by ring
  obtain ⟨P,mem,lo,hi⟩:=inflated_interval (by decide : 0<262144) ov.pos vV
    ((by decide : Odd 29929).mul ov) five (by omega) ord norm (M:=M) (by norm_num [M])
    (by norm_num [M]) b
  have gap : ∀P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)),(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P≤M → ¬262144*M≤262145*(fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) P*Z := by decide +kernel
  exact gap P mem lo hi
end OMA.ResidualGaussian

/- Exclusion for the original unitary balance after adjoining arbitrary sufficiently large prime factors. -/
namespace OMA.ResidualGaussian
open Finset

theorem unitary_product {x y : ℕ} (xp : 0<x) (yp : 0<y) (cop : x.Coprime y) :
    (∏p∈(x*y).primeFactors,(1+p^(x*y).factorization p))=
      (∏p∈x.primeFactors,(1+p^x.factorization p))*(∏p∈y.primeFactors,(1+p^y.factorization p)) := by
  have apart : Disjoint x.primeFactors y.primeFactors := disjoint_left.mpr (fun p px py=>
    Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors px).one_lt
      (Nat.dvd_of_mem_primeFactors px) (Nat.dvd_of_mem_primeFactors py) cop)
  rw [Nat.primeFactors_mul xp.ne' yp.ne',prod_union apart]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have no : ¬p∣y := fun dv=>disjoint_left.mp apart hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,dv,yp.ne'⟩)
    rw [Nat.factorization_mul xp.ne' yp.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,add_zero]
  · apply prod_congr rfl
    intro p hp
    have no : ¬p∣x := fun dv=>disjoint_left.mp apart (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,dv,xp.ne'⟩) hp
    rw [Nat.factorization_mul xp.ne' yp.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add]

set_option maxRecDepth 32768 in
theorem mixed_extensions_original {a v : ℕ} (ov : Odd v)
    (rough : ∀r∈v.primeFactors,max 314 (40*v.primeFactorsList.length)≤r)
    {S : Finset ℕ} (ar : a%4=2) (pr : ∀q∈S,q.Prime ∧ ¬q∣2^a*(18705625*v))
    (flat : (∏p∈(2^a*(18705625*v)).primeFactors,(1+p^(2^a*(18705625*v)).factorization p))*
      (∏q∈S,(1+q))=2*(2^a*(18705625*v))*(∏q∈S,q)) : False := by
  let V:=∏r∈v.primeFactors,(1+r^v.factorization r)
  have ap : 0<a := by omega
  have opr : Odd (18705625*v) := (by decide : Odd 18705625).mul ov
  have co : Nat.Coprime 18705625 v := by
    apply Nat.coprime_of_dvd
    intro r pp d dv
    have hs : r∈(18705625:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨pp,d,by decide⟩
    have mx : ∀q∈(18705625:ℕ).primeFactors,q≤173 := by decide +kernel
    have up:=mx r hs
    have low:=(le_max_left 314 _).trans (rough r (Nat.mem_primeFactors.mpr ⟨pp,dv,ov.pos.ne'⟩))
    omega
  have factors : (∏p∈(2^a*(18705625*v)).primeFactors,(1+p^(2^a*(18705625*v)).factorization p))=
      (2^a+1)*(18736180*V) := by
    rw [unitary_product (by positivity : 0<2^a) opr.pos (opr.coprime_two_left.pow_left a),
      unitary_product (by decide : 0<18705625) ov.pos co,Nat.primeFactors_prime_pow ap.ne' Nat.prime_two,
      prod_singleton,Nat.factorization_pow_self Nat.prime_two]
    rw [show (∏p∈(18705625:ℕ).primeFactors,(1+p^(18705625:ℕ).factorization p))=18736180 by decide +kernel]
    rw [Nat.add_comm 1]
  have ord (q : ℕ) (h : q∈S) : q.Prime ∧ q≠2 ∧ ¬q∣18705625*v :=
    ⟨(pr q h).1,fun x=>by subst q; exact (pr 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ap.ne') _),
      fun dc=>(pr q h).2 (dvd_mul_of_dvd_right dc _)⟩
  apply core18705625_extensions ov (unitary_ge_core ov.pos) (unitary_cost ov.pos) rough ar ord
  rw [factors] at flat
  rw [pow_succ]
  simpa only [V,Nat.add_comm 1,mul_assoc,mul_comm,mul_left_comm] using flat

end OMA.ResidualGaussian

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R3
open Finset
-- The odd core factorization below is from Denyven’s reduction in PR 45259.
/-- Factor the prime-power contributions from 2 and from the odd core. -/
private lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by obtain ⟨n, hn⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]

def H1 : Prop :=
  ∀ (d s : ℕ) (T : Finset ℕ), ∃ K : ℕ, ∀ (m i e : ℕ) (L R : Finset ℕ),
    e.Prime → (d/e).Prime → e≠d/e →
    Odd d → Odd m → 5*d<2^s → 2^s<10*d →
    e∣d → 1<e → e<d → m=i+Nat.log 2 e → 2^s*e≤10*d*2^(Nat.log 2 e) →
    Disjoint L R → (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) →
    (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) →
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q) →
    let Z:=T∪(L∪R)
    (Z.filter (fun p=>p∣1+2^(2*m) ∧ p%3=1 ∧ ∃q∈Z,ordCompl[2] (1+q)∈Z ∧
          32∣1+q ∧ q%3=1 ∧ 1+p=2*q)).card≤K

def H2 : Prop :=
  ∀ (d s : ℕ) (T : Finset ℕ), ∃ K : ℕ, ∀ (m i e : ℕ) (L R : Finset ℕ),
    (¬e.Prime ∨ ¬(d/e).Prime) →
    Odd d → Odd m → 5*d<2^s → 2^s<10*d →
    e∣d → 1<e → e<d → m=i+Nat.log 2 e → 2^s*e≤10*d*2^(Nat.log 2 e) →
    Disjoint L R → (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) →
    (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) →
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q) →
    let Z:=T∪(L∪R)
    (Z.filter (fun p=>p∣1+2^(2*m) ∧ p%3=1 ∧ ∃q∈Z,ordCompl[2] (1+q)∈Z ∧
          32∣1+q ∧ q%3=1 ∧ 1+p=2*q)).card≤K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1.H2 := by
  intro distinct composite c oc _
  let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
  have cu : c≤U := OMA.GeneralDirectCap.unitary_ge oc.pos
  obtain ⟨T,_,model⟩:=OMA.ResidualGaussian.fixed_split_only oc cu
  let N:=U*(∏q∈T,(q+1))
  let D:=c*(∏q∈T,q)
  let s:=(N/N.gcd D).factorization 2
  let d:=(D/N.gcd D)/5
  let cut:=max 80 (Nat.clog 2 (32*d^2))
  obtain ⟨J,ones⟩:=distinct d s T
  obtain ⟨K,many⟩:=composite d s T
  refine ⟨max (max J K) ((4*cut-2)/10),?_⟩
  intro a S b u ha hsz sub pr flat
  by_cases ar : a%4=2
  swap
  · simp [ar]
  let l:=a/4
  let m:=2*l+1
  have idx : m=2*l+1 := rfl
  have ax : a=2*m := by dsimp [m,l];omega
  let X:=S.filter (fun p=>a%4=2 ∧ p∣1+2^a ∧ p%3=1 ∧ ∃q∈S,ordCompl[2] (1+q)∈S ∧
    32∣1+q ∧ q%3=1 ∧ 1+p=2*q)
  change X.card≤_
  by_cases lim : cut≤l
  swap
  · have ins : X⊆S.filter (fun p=>p∣1+2^a ∧ p%3=1 ∧ ∃q∈S,ordCompl[2] (1+q)∈S ∧
        32∣1+q ∧ 1+p=2*q) := by
      intro p h
      obtain ⟨ps,_,dv,res,q,qs,rs,shift,_,link⟩:=mem_filter.mp h
      exact mem_filter.mpr ⟨ps,dv,res,q,qs,rs,shift,link⟩
    have cb:=OMA.ResidualGaussian.direct_card_ten (by omega : 0<a) (fun q h=>(pr q h).1)
    have sm:=card_le_card ins
    omega
  have prime q (h : q∈S) : q.Prime ∧ q≠2 ∧ ¬q∣c :=
    ⟨(pr q h).1,by have:=(mem_Icc.mp (sub h)).1;omega,fun dv=>(pr q h).2 (dvd_mul_of_dvd_right dv _)⟩
  have bal : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q) := by
    have power : (2:ℕ)^a=4^m := by rw [ax,pow_mul];rfl
    change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))=
      2*(2^a*c)*(∏q∈S,q) at flat
    rw [split_core (a:=a) (by omega) oc] at flat
    rw [←power,←ax,pow_succ]
    simpa only [U,Nat.add_comm 1,mul_assoc,mul_comm,mul_left_comm] using flat
  have big : 80≤l := (le_max_left ..).trans lim
  have span : 32*d^2≤2^l := (Nat.le_pow_clog (by decide : 1<2) _).trans
    (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans lim))
  obtain ⟨od,_,gx,ux,L,R,e,i,union,dis,ord,ed,one,lt,ix,disc,left,right⟩:=
    model m l S idx ⟨by omega,span⟩ prime bal
  let Z:=T∪(L∪R)
  have sz : S⊆Z := by
    dsimp only [Z]
    rw [union,union_sdiff_self_eq_union]
    exact subset_union_right
  let Y:=(Z.filter (fun p=>p∣1+2^(2*m) ∧ p%3=1 ∧ ∃q∈Z,ordCompl[2] (1+q)∈Z ∧
          32∣1+q ∧ q%3=1 ∧ 1+p=2*q))
  have incl : X⊆Y := by
    intro p h
    obtain ⟨ps,_,dv,res,q,qs,rs,shift,mod,link⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨sz ps,ax ▸ dv,res,q,sz qs,sz rs,shift,mod,link⟩
  have om : Odd m := ⟨l,idx⟩
  have card := card_le_card incl
  by_cases simple : e.Prime ∧ (d/e).Prime
  · by_cases equal : e=d/e
    · have dp : d=e^2 := calc d=e*(d/e) := (Nat.mul_div_cancel' ed).symm
                              _ = e^2 := by rw [←equal,pow_two]
      exact (OMA.ResidualGaussian.full_square_impossible idx big span od gx ux ed one lt ix disc dis ord left right simple.1 dp).elim
    · have paid : Y.card≤J:=ones m i e L R simple.1 simple.2 equal od om gx ux ed one lt ix disc dis ord left right
      omega
  · have comp : ¬e.Prime ∨ ¬(d/e).Prime := not_and_or.mp simple
    have paid : Y.card≤K:=many m i e L R comp od om gx ux ed one lt ix disc dis ord left right
    omega
end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R3
