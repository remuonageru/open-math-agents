from pathlib import Path
out=['''import ArithC
import ArithS
import TwoMoves
import OneToken

namespace ExactTwo
open OMA.S_oeis_a347637
open PebblingLift PebbleDP

def ColClass (k N : ℕ) : Prop :=
  ∀ x a b d : ℕ, x≤k → a≤k → b≤k → d≤k → a≤b → b≤d → total (CB k x a b d)=N →
    (nextWins k (CB k x a b d)=false ↔ C x a b d)
def SplitClass (k N : ℕ) : Prop :=
  ∀ x y a b : ℕ, x≤k → y≤k → a≤k → b≤k → x≤y → a≤b → total (SB k x y a b)=N →
    (nextWins k (SB k x y a b)=false ↔ S x y a b)

def Before (k N : ℕ) : Prop := ∀ M<N, ColClass k M ∧ SplitClass k M
''']
for kind in ['C','S']:
 if kind=='C':
  types='x p a b';bnd='(hx : x≤k) (hp : p≤k) (ha : a≤k) (hb : b≤k)';mon='(hab : a≤b) ';formal='CI x p a b';test=['  by_cases h0 : p≤a','  ·','  · by_cases h1 : p≤b','    ·','    ·'];cas=[('x p a b',[0,1,2,3]),('x a p b',[0,2,1,3]),('x a b p',[0,3,1,2])]
 else:
  types='x y a b';bnd='(hx : x≤k) (hy : y≤k) (ha : a≤k) (hb : b≤k)';mon='';formal='SI x y a b';test=['  by_cases h0 : x≤y','  · by_cases h1 : a≤b','    ·','    ·','  · by_cases h1 : a≤b','    ·','    ·'];cas=[('x y a b',[0,1,2,3]),('x y b a',[0,1,3,2]),('y x a b',[1,0,2,3]),('y x b a',[1,0,3,2])]
 board=f'{kind}B k {types}';out +=[f'theorem loose{kind} {{k N : ℕ}} (prev : Before k N) ({types} : ℕ) {bnd} {mon}(lower : total ({board})<N) :',f'    nextWins k ({board})=false ↔ {formal} := by'];idx=0
 for line in test:
  if not line.strip().endswith('·'):out.append(line);continue
  args,perm=cas[idx];idx+=1;sp=' '*(len(line)-1);indent=sp+'  ';bb=f'{kind}B k {args}';code=[]
  if perm!=[0,1,2,3]:
   code +=[f'let f : Fin 4 → Fin 4 := ![{",".join(map(str,perm))}]','let e := Equiv.ofBijective f (by decide)',f'have q : {board} = ({bb}) ∘ e := by',f'  funext i; fin_cases i <;> rfl',f'rw [q,nextWins_perm]']
  code +=[f'have low : total ({bb}) < N := by simp [total,{kind}B] at lower ⊢; omega',f'have h := (prev _ low).{1 if kind=="C" else 2} {args} '+ ' '.join('h'+t for t in args.split())+' (by omega) (by omega) rfl']
  code +=[f'simpa (disch := omega) only [{"CI" if kind=="C" else "SI,min_def,max_def"},if_pos,if_neg] using h']
  out +=[line+' '+code[0],*[indent+t for t in code[1:]]]
out +=['''
lemma single_original (k x a b d : ℕ) (hx : x≤k) (ha : a≤k) (hb : b≤k) (hd : d≤k) :
    nextWins k ![k+1+x,a,b,d]=false ↔ Solo x a b d := by
  let c : Position := ![k+1+x,a,b,d]
  have hh := one_token_iff k c 0 (by simp [c]) (by simp [c]; omega) (by
    intro i hi; fin_cases i <;> simp_all [c])
  change nextWins k c=false ↔ _
  rw [hh]
  constructor
  · intro h
    have h1:=h 1 (by decide); have h2:=h 2 (by decide); have h3:=h 3 (by decide)
    simp [c] at h1 h2 h3
    unfold Solo
    exact_mod_cast (And.intro h1 (And.intro h2 h3))
  · rintro ⟨h1,h2,h3⟩ i hi
    fin_cases i <;> simp_all [c] <;> omega

lemma passive_loss {k N : ℕ} (prev : Before k N) (u t p q : ℕ) (hu:u≤k) (ht:t≤k) (hp:p≤k) (hq:q≤k)
    (low : total (PB k u t p q)<N) : nextWins k (PB k u t p q)=false ↔ toPassive k u t p q := by
  by_cases pos : 0<t
  · have eq : PB k u t p q = SB k u (t-1) p q := by funext i; fin_cases i <;> simp [PB,SB] <;> omega
    rw [eq] at low ⊢
    have h := looseS prev u (t-1) p q hu (by omega) hp hq low
    have ht' : 0 < (t:ℤ) := by omega
    simpa only [toPassive,if_pos ht',Nat.cast_sub (show 1≤t by omega),Nat.cast_one] using h
  · have : t=0 := by omega
    subst t
    simpa [PB,toPassive] using single_original k u k p q hu (le_refl _) hp hq

lemma active_loss {k N : ℕ} (prev : Before k N) (u v a b : ℕ) (hu:u≤k) (hv:v≤k) (ha:a≤k) (hb:b≤k)
    (hab : a≤b) (low : total (AB k u v a b)<N) : nextWins k (AB k u v a b)=false ↔ toActive u v a b := by
  by_cases pos : 0<v
  · have eq : AB k u v a b = CB k (v-1) u a b := by funext i; fin_cases i <;> simp [AB,CB] <;> omega
    rw [eq] at low ⊢
    have h := looseC prev (v-1) u a b (by omega) hu ha hb hab low
    have hv' : 0 < (v:ℤ) := by omega
    simpa only [toActive,hv',true_and,Nat.cast_sub (show 1≤v by omega),Nat.cast_one] using h
  · have : v=0 := by omega
    subst v
    have eq : AB k u 0 a b = ![k+1+k,u,a,b] := by funext i; fin_cases i <;> simp [AB] <;> omega
    rw [eq,single_original k k u a b (le_refl _) hu ha hb]
    simp [toActive,Solo]; omega
''']
out+=['theorem both (k : ℕ) : ∀ N : ℕ, ColClass k N ∧ SplitClass k N := by','  intro N','  induction N using Nat.strong_induction_on with','  | h N prev =>','    constructor']
for kind in ['C','S']:
 if kind=='C':
  names='x a b d';bounds='hx ha hb hd';orders='h1 h2';tab=[('passive_loss','x a b d'),('passive_loss','x b a d'),('passive_loss','x d a b')];bargs='ha hb hd'
 else:
  names='x y a b';bounds='hx hy ha hb';orders='h1 h2';tab=[('active_loss','x y a b'),('passive_loss','y a x b'),('passive_loss','y b x a'),('active_loss','y x a b'),('passive_loss','x a y b'),('passive_loss','x b y a')];bargs='ha hb'
 out +=[f'    · intro {names} {bounds} {orders} totalEq',f'      have rule := {kind}children k {names} {bargs}']
 for i,(f,arg) in enumerate(tab):out +=[f'      have q{i} := {f} prev {arg} '+' '.join('h'+z for z in arg.split())+(' h2' if f=='active_loss' else '')+f' (by simp [total,{kind}B,PB,AB] at totalEq ⊢; omega)']
 out +=[f'      rw [{",".join(f"q{i}" for i in range(len(tab)))}] at rule',f'      have ar := correct{kind} k '+names+' '+' '.join('(by omega)' for _ in range(10)),f'      rw [ar]','      exact (by simpa only [not_congr rule,not_true_eq_false] using (show (nextWins k ('+kind+'B k '+names+'))=false ↔ ¬(nextWins k ('+kind+'B k '+names+'))=true from by cases nextWins k ('+kind+'B k '+names+') <;> simp))']
# Use direct trans rather than rewriting a negation by simp.
out=[("      exact (show _ ↔ ¬(nextWins k ("+('CB k x a b d' if 'CB k' in l else 'SB k x y a b')+"))=true from by simp).trans (not_congr rule)" if 'not_congr rule,not_true_eq_false' in l else l) for l in out]
out +=['''
theorem col_loses_iff (k x a b d : ℕ) (_hk : 0<k) (hx : x≤k) (ha : a≤k) (hb : b≤k) (hd : d≤k) (ord1 : a≤b) (ord2 : b≤d) :
    nextWins k ![2*(k+1)+x,a,b,d]=false ↔ C x a b d := (both k _).1 _ _ _ _ hx ha hb hd ord1 ord2 rfl

theorem split_loses_iff (k x y a b : ℕ) (_hk : 0<k) (hx:x≤k) (hy:y≤k) (ha:a≤k) (hb:b≤k) (active:x≤y) (passive:a≤b) :
    nextWins k ![k+1+x,k+1+y,a,b]=false ↔ S x y a b := (both k _).2 _ _ _ _ hx hy ha hb active passive rfl

end ExactTwo'''];Path('TwoGame.lean').write_text('\n'.join(out)+'\n')
