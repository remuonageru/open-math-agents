from pathlib import Path
out=['''import TwoRules
import Lift
import Symmetry

namespace ExactTwo
open OMA.S_oeis_a347637
open PebblingLift PebbleDP

def CB (k x a b d : ℕ) : Position := ![2*(k+1)+x,a,b,d]
def SB (k x y a b : ℕ) : Position := ![k+1+x,k+1+y,a,b]
def PB (k u t p q : ℕ) : Position := ![k+1+u,k+t,p,q]
def AB (k u v a b : ℕ) : Position := ![2*k+1+v,u,a,b]

def total (c : Position) : ℕ := c 0+c 1+c 2+c 3
''']
for kind in ['C','S']:
 if kind=='C':args='x a b d'; bound=('a','b','d');moves=[(0,1,'PB k x a b d',[0,1,2,3]),(0,2,'PB k x b a d',[0,2,1,3]),(0,3,'PB k x d a b',[0,2,3,1])]
 else:args='x y a b';bound=('a','b');moves=[(0,1,'AB k x y a b',[1,0,2,3]),(0,2,'PB k y a x b',[2,0,1,3]),(0,3,'PB k y b x a',[2,0,3,1]),(1,0,'AB k y x a b',[0,1,2,3]),(1,2,'PB k x a y b',[0,2,1,3]),(1,3,'PB k x b y a',[0,2,3,1])]
 typ=f'{kind}B k {args}'; out+=[f'theorem {kind}children (k {args} : ℕ) '+ ' '.join(f'(h{x} : {x}≤k)' for x in bound)+' :',f'    nextWins k ({typ})=true ↔ '+ ' ∨ '.join(f'nextWins k ({ch})=false' for _,_,ch,_ in moves)+' := by']
 for t,(i,j,ch,perm) in enumerate(moves):
  out +=[f'  have e{t} : nextWins k (move k ({typ}) {i} {j}) = nextWins k ({ch}) := by',f'    let f : Fin 4 → Fin 4 := ![{",".join(map(str,perm))}]','    let e := Equiv.ofBijective f (by decide)',f'    have hp : move k ({typ}) {i} {j} = ({ch}) ∘ e := by',f'      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega','    rw [hp,nextWins_perm]']
 out+=['  rw [winning_move]','  constructor','  · rintro ⟨i,j,ij,legal,lose⟩','    fin_cases i <;> fin_cases j <;> first | exact False.elim (ij rfl) | skip',f'    all_goals first | (simp [{kind}B] at legal; omega) | skip']
 for j,(i,d,ch,_) in enumerate(moves):
  inj='('*0+('Or.inr ('*j)+('Or.inl ' if j<len(moves)-1 else '')+'lose'+')'*j
  out+=[f'    · change nextWins k (move k ({typ}) {i} {d}) = false at lose',f'      rw [e{j}] at lose',f'      exact {inj}']
 out+=['  · intro h','    rcases h with '+'|'.join('h' for _ in moves)]
 for t,(i,j,ch,_) in enumerate(moves):out +=[f'    · exact ⟨{i},{j},by decide,by simp [{kind}B] <;> omega,e{t}.trans h⟩']
out+=['end ExactTwo'];Path('TwoMoves.lean').write_text('\n'.join(out)+'\n')
