#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "${1:?pass the path to the pinned formal-conjectures checkout}"
for mod in OMAStatements/S_oeis_a347637 PeerReduction Closure PairSeven H4Core H4Sort H4Equiv H4Affine H4Verify H4Bridge H4Final H4T0 H4T1 H4T2 H4T3 H4T4 H4T5 H4T6 H4T7 H4T8 H4T9 H4T10 H4T11 H4T12 H4T13 H4T14 H4Cases ModularConclusion Lift Symmetry DPTypes Recurrence Endpoint Table3 Table5 SevenDPTypes SevenRecurrence SevenEndpoint SevenBase H2LinkCore H2Link FinalH4Audit; do
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -R "$1" -o "$1/$2.olean" "$1/$2.lean"' _ "$src" "$mod"
done
for mod in OMAReductions/R_oeis_a347637_R1 H2Identity; do
  lake env bash -c 'export LEAN_PATH="$1/prior-identity:$1:$LEAN_PATH"; lean -R "$1/prior-identity" -o "$1/prior-identity/$2.olean" "$1/prior-identity/$2.lean"' _ "$src" "$mod"
done
