#!/usr/bin/env bash
set -eu
src=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Pass the path to the built formal-conjectures checkout}"
lake env bash -c 'set -eu; export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; shift; for m do lean -R . -o "$m.olean" "$m.lean"; done' _ "$src" H4Core TwoRules Q3Base Q3R0 Q3R1 Q3R2 Q3R3 Q3R4 Q3R5 Q3R6 Q3R7 Q3R8 Q3R9 Q3R10 Q3R11 Q3R12 Q3Block12 Q3Block16 Q3Block20 Q3Block24 Q3Rows H4Sort H4Equiv OMAStatements/S_oeis_a347637 Lift Mirror Backward SevenKPart OneToken Symmetry Q3Game ArithC0 ArithC ArithS0 ArithS1 ArithS TwoMoves TwoGame Q3Lower Q3OrbitShape H4Bridge Q3BoundaryWin Q3Orbit ThreeTied ThreeExact
