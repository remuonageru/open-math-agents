import Closure
import H4Final
import H4Cases
import Table3
import Table5
import SevenBase

namespace PebbleEndpoint
open OMA.S_oeis_a347637 OMA.R_oeis_a347637_R1

/-- Assemble the finite bases, non-pairing strategy and verified H4 preservation. -/
theorem original_of_h3 (h3 : OMA.R_oeis_a347637_R1.H3) : type_of% @OMA.S_oeis_a347637.main := by
  apply OMA.R_oeis_a347637_R1.main _ PebbleClosure.structural h3 (PebbleH4.h4_of_cases PebbleH4.all_cases)
  rintro k (rfl|rfl|rfl) c total loss
  · exact PebbleDP.classification3 c (by simpa using total) loss
  · exact PebbleDP.classification5 c (by simpa using total) loss
  · exact PebbleSeven.classification7 c (by simpa using total) loss

end PebbleEndpoint
#print axioms PebbleEndpoint.original_of_h3
