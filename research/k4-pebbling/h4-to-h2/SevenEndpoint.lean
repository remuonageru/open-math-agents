import SevenDPTypes

namespace PebbleSeven
open PebbleDP
open OMA.S_oeis_a347637

def HasLoss (k m : ℕ) : Prop :=
  ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false

def Classified (k m : ℕ) : Prop :=
  ∀ c : Position, (∑ i,c i)=m → nextWins k c=false →
    ((c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2))

theorem base_model (k mask : ℕ) (h : bit mask ⟨0,0,0,0⟩ = true) : Model k 0 mask := by
  intro s _ hm
  have hn : nextWins k (asPos s) = false := by
    simp [nextWins,asPos_total,hm,winsWithFuel]
  have hz : s = ⟨0,0,0,0⟩ := by
    obtain ⟨a,b,c,d⟩ := s
    change a+b+c+d=0 at hm
    congr 1 <;> omega
  exact ⟨fun _ => hz ▸ h, fun _ => hn⟩

def witnessOK (m mask : ℕ) (s : Four) : Bool :=
  decide (s.a ≤ s.b ∧ s.b ≤ s.c ∧ s.c ≤ s.d ∧ mass s = m) && bit mask s

theorem witness_model {k m mask : ℕ} (model : Model k m mask) (s : Four)
    (proof : witnessOK m mask s = true) : HasLoss k m := by
  simp only [witnessOK,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨⟨hab,hbc,hcd,hm⟩,hb⟩ := proof
  exact ⟨asPos s,(asPos_total s).trans hm,(model s ⟨hab,hbc,hcd⟩ hm).mpr hb⟩

def classifiedOK (m mask : ℕ) : Bool :=
  (states m).all fun s => !(bit mask s) || (s.a == s.b && s.c == s.d)

theorem classified_model {k m mask : ℕ} (model : Model k m mask)
    (proof : classifiedOK m mask = true) : Classified k m := by
  intro c hc lose
  let s := sort4 (ofPos c)
  have hs : sorted s := sort4_sorted _
  have hm : mass s = m := by
    rw [←asPos_total,sort4_total,asPos_ofPos,hc]
  have win : nextWins k (asPos s) = false := by
    rw [sort4_nextWins,asPos_ofPos,lose]
  have hb := (model s hs hm).mp win
  have check := List.all_eq_true.mp proof s (mem_states s m hs hm)
  change (!bit mask s || (s.a == s.b && s.c == s.d)) = true at check
  simp only [hb,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at check
  exact (sort4_paired _).mp (Or.inl check)

end PebbleSeven
