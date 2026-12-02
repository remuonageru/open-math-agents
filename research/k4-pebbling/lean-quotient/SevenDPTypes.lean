import Symmetry

namespace PebbleSeven
open PebbleDP
open OMA.S_oeis_a347637

def mass (s : Four) : ℕ := s.a+s.b+s.c+s.d

theorem asPos_total (s : Four) : (∑ i,asPos s i) = mass s := by
  rw [Fin.sum_univ_four]
  rfl

def bit (mask : ℕ) (s : Four) : Bool := mask.testBit ((21*s.a+s.b)*32+s.c)

def Model (k m mask : ℕ) : Prop := ∀ s, sorted s → mass s=m →
  (nextWins k (asPos s)=false ↔ bit mask s=true)

def states (m : ℕ) : List Four :=
  (List.range (m/4+1)).flatMap fun a =>
    (List.range ((m-a)/3+1-a)).flatMap fun x =>
      let b := a+x
      (List.range ((m-a-b)/2+1-b)).map fun y =>
        let c := b+y
        ⟨a,b,c,m-a-b-c⟩

theorem mem_states (s : Four) (m : ℕ) (h : sorted s) (hm : mass s=m) : s∈states m := by
  obtain ⟨a,b,c,d⟩ := s
  change a≤b ∧ b≤c ∧ c≤d at h
  change a+b+c+d=m at hm
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b-a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨c-b,List.mem_range.mpr (by omega),?_⟩
  change Four.mk a (a+(b-a)) (a+(b-a)+(c-b)) (m-a-(a+(b-a))-(a+(b-a)+(c-b))) = _
  congr 1 <;> omega

end PebbleSeven
