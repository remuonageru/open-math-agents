import Routes
namespace PebbleEndpoint
open PebbleQuotient PebbleH4 OMA.S_oeis_a347637

def orbitTest {A : Type*} (q : Position) (r : V → A) (a b c d : ℕ) (P : A → A → A → A → Prop) :=
  anyRoute (fun i j u v => q i=a ∧ q j=b ∧ q u=c ∧ q v=d ∧ P (r i) (r j) (r u) (r v))

theorem orbitTest_iff (s : State) (a b c d : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    orbitTest s.q s.r a b c d P ↔ ∃ A B C D, P A B C D ∧ qOrbit s ![a,b,c,d] ![A,B,C,D] := by
  simp only [orbitTest,orbit4,anyRoute_iff]
  constructor
  · rintro ⟨e,hq,hq',hq'',hq''',p⟩
    exact ⟨_,_,_,_,p,e,hq,hq',hq'',hq''',rfl,rfl,rfl,rfl⟩
  · rintro ⟨A,B,C,D,p,e,hq,hq',hq'',hq''',ha,hb,hc,hd⟩
    exact ⟨e,hq,hq',hq'',hq''',by simpa only [ha,hb,hc,hd] using p⟩

theorem orbBoard (s : State) (k a b c d A B C D : ℕ) (hs : s.bounded k)
    (hA : A≤k) (hB : B≤k) (hC : C≤k) (hD : D≤k) :
    qOrbit s ![a,b,c,d] ![A,B,C,D] ↔ Reordered (s.board k)
       ![a*(k+1)+A,b*(k+1)+B,c*(k+1)+C,d*(k+1)+D] := by
  have h := qOrbit_iff_reordered s k hs ![a,b,c,d] ![A,B,C,D] (by intro i;fin_cases i <;> assumption)
  have eq : (fun i : V => ![a,b,c,d] i*(k+1)+![A,B,C,D] i) =
      ![a*(k+1)+A,b*(k+1)+B,c*(k+1)+C,d*(k+1)+D] := by
    funext i;fin_cases i <;> rfl
  rwa [eq] at h

def fiveDigits (k : ℕ) (s : State) : Prop :=
  (∃ t≤k, ∃ r≤k, (t=0 ∨ (r≤t ∧ t≠r+2) ∨ (t=1 ∧ r=k)) ∧
       qOrbit s ![0,0,0,5] ![0,0,t,r]) ∨
  (∃ r≤k, 0<r ∧ qOrbit s ![0,1,1,3] ![0,0,0,r]) ∨
  qOrbit s ![0,0,0,5] ![0,1,1,2] ∨
  qOrbit s ![0,0,0,5] ![1,1,1,3] ∨
  qOrbit s ![0,0,0,5] ![1,1,1,k] ∨
  qOrbit s ![0,1,1,3] ![1,0,0,k]

theorem fiveDigits_iff (s : State) (k : ℕ) (hk : 3≤k) (hs : s.bounded k) :
    fiveDigits k s ↔ Five k (s.board k) := by
  have A (t r : ℕ) (ht : t≤k) (hr : r≤k) :=
    orbBoard s k 0 0 0 5 0 0 t r hs (by omega) (by omega) ht hr
  have B (r : ℕ) (hr : r≤k) :=
    orbBoard s k 0 1 1 3 0 0 0 r hs (by omega) (by omega) (by omega) hr
  have C := orbBoard s k 0 0 0 5 0 1 1 2 hs (by omega) (by omega) (by omega) (by omega)
  have D := orbBoard s k 0 0 0 5 1 1 1 3 hs (by omega) (by omega) (by omega) (by omega)
  have E := orbBoard s k 0 0 0 5 1 1 1 k hs (by omega) (by omega) (by omega) (by omega)
  have F := orbBoard s k 0 1 1 3 1 0 0 k hs (by omega) (by omega) (by omega) (by omega)
  simp only [zero_mul,one_mul,zero_add,add_zero] at A B C D E F
  simp only [fiveDigits,Five,show 6*(k+1)-1=5*(k+1)+k by omega,
    show 4*(k+1)-1=3*(k+1)+k by omega,C,D,E,F]
  apply or_congr
  · apply exists_congr; intro t
    apply and_congr_right;intro ht
    apply exists_congr;intro r
    apply and_congr_right;intro hr
    exact and_congr_right (fun _ => A t r ht hr)
  · exact or_congr (exists_congr (fun r => and_congr_right (fun hr => and_congr_right (fun _ => B r hr)))) Iff.rfl

def fiveRaw (k : ℤ) (q : Position) (r : V → ℤ) : Prop :=
  orbitTest q r 0 0 0 5 (fun a b t x => a=0 ∧ b=0 ∧ (t=0 ∨ (x≤t ∧ t≠x+2) ∨ (t=1 ∧ x=k))) ∨
  orbitTest q r 0 1 1 3 (fun a b c x => a=0 ∧ b=0 ∧ c=0 ∧ 0<x) ∨
  orbitTest q r 0 0 0 5 (fun a b c d => a=0 ∧ b=1 ∧ c=1 ∧ d=2) ∨
  orbitTest q r 0 0 0 5 (fun a b c d => a=1 ∧ b=1 ∧ c=1 ∧ d=3) ∨
  orbitTest q r 0 0 0 5 (fun a b c d => a=1 ∧ b=1 ∧ c=1 ∧ d=k) ∨
  orbitTest q r 0 1 1 3 (fun a b c d => a=1 ∧ b=0 ∧ c=0 ∧ d=k)

def pairedRaw (q : Position) (r : V → ℤ) : Prop :=
  (q 0=q 1 ∧ q 2=q 3 ∧ r 0=r 1 ∧ r 2=r 3) ∨
  (q 0=q 2 ∧ q 1=q 3 ∧ r 0=r 2 ∧ r 1=r 3) ∨
  (q 0=q 3 ∧ q 1=q 2 ∧ r 0=r 3 ∧ r 1=r 2)

def sixRaw (q : Position) (r : V → ℤ) : Prop :=
  pairedRaw q r ∨
  orbitTest q r 0 1 1 4 (fun a b c d => a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨
  orbitTest q r 0 0 1 5 (fun a b c d => a=1 ∧ b=1 ∧ c=0 ∧ d=0) ∨
  orbitTest q r 1 1 1 3 (fun a b c d => a=0 ∧ b=0 ∧ c=0 ∧ d=0)

private theorem castLit1 (n : ℕ) : ((n:ℤ)=1) ↔ n=1 := by omega
private theorem castLit2 (n : ℕ) : ((n:ℤ)=2) ↔ n=2 := by omega
private theorem castLit3 (n : ℕ) : ((n:ℤ)=3) ↔ n=3 := by omega

theorem sixRaw_iff (k : ℕ) (s : State) (hk : 1≤k) (hs : s.bounded k) :
    sixRaw s.q (fun i => (s.r i : ℤ)) ↔ Six k (s.board k) := by
  rw [← sixDigits_iff s k hk hs]
  unfold sixRaw sixDigits
  apply or_congr
  · simp only [pairedRaw,pairDigits,PairZ,Prod.mk.injEq,Int.natCast_inj]
    tauto
  · simp only [orbit4,orbitTest,Int.natCast_eq_zero,castLit1]

def inZ (s : State) : V → ℤ := fun i => (s.r i : ℤ)

private theorem rawOrbit (k : ℕ) (s : State) (a b c d : ℕ) (P : ℤ → ℤ → ℤ → ℤ → Prop) :
    orbitTest s.q (inZ s) a b c d P ↔ ∃ A B C D : ℕ, P A B C D ∧ qOrbit s ![a,b,c,d] ![A,B,C,D] :=
  orbitTest_iff s a b c d (fun A B C D => P A B C D)

private theorem qorbit_bound (k : ℕ) (s : State) (hb : s.bounded k) {q r : Position}
    (h : qOrbit s q r) (i : V) : r i ≤ k := by
  obtain ⟨e,_,hr⟩ := (coords_qOrbit ..).mp h
  simpa only [← hr i] using hb (e i)

theorem fiveRaw_iff (k : ℕ) (s : State) (hk : 3≤k) (hs : s.bounded k) :
    fiveRaw k s.q (inZ s) ↔ Five k (s.board k) := by
  rw [← fiveDigits_iff s k hk hs]
  simp only [fiveRaw, fiveDigits,rawOrbit k]
  push_cast
  simp only [Int.natCast_eq_zero,castLit1,castLit2,castLit3,Int.natCast_inj,Int.ofNat_eq_coe,
    Int.natCast_pos] 
  constructor
  · rintro (⟨_,_,t,r,⟨a,b,g⟩,o⟩ | ⟨_,_,_,r,⟨a,b,c,g⟩,o⟩ |
      ⟨_,_,_,_,⟨a,b,c,d⟩,o⟩ | ⟨_,_,_,_,⟨a,b,c,d⟩,o⟩ |
      ⟨_,_,_,_,⟨a,b,c,d⟩,o⟩ | ⟨_,_,_,_,⟨a,b,c,d⟩,o⟩)
    · subst_vars
      exact Or.inl ⟨t,qorbit_bound k s hs o 2,r,qorbit_bound k s hs o 3,by omega,o⟩
    · subst_vars
      exact Or.inr (Or.inl ⟨r,qorbit_bound k s hs o 3,by omega,o⟩)
    all_goals subst_vars
    all_goals first | exact Or.inr (Or.inr (Or.inl o)) | exact Or.inr (Or.inr (Or.inr (Or.inl o))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl o)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr o))))
  · rintro (⟨t,ht,r,hr,g,o⟩ | ⟨r,hr,g,o⟩ | o | o | o | o)
    · exact Or.inl ⟨0,0,t,r,⟨rfl,rfl,by omega⟩,o⟩
    · exact Or.inr (Or.inl ⟨0,0,0,r,⟨rfl,rfl,rfl,by omega⟩,o⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨0,1,1,2,by decide,o⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1,1,1,3,by decide,o⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1,1,1,k,by simp,o⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1,0,0,k,by simp,o⟩))))

end PebbleEndpoint
#print axioms PebbleEndpoint.fiveDigits_iff
#print axioms PebbleEndpoint.sixRaw_iff
#print axioms PebbleEndpoint.fiveRaw_iff
