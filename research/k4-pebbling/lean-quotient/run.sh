#!/usr/bin/env bash
set -eu
: "${OMA_DIR:?Set OMA_DIR to the formal-conjectures checkout}"
here=$(cd "$(dirname "$0")" && pwd)
cd "$OMA_DIR"
export LEAN_PATH="$here:${LEAN_PATH:-}"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -R "$1" -o "$1/OMAStatements/S_oeis_a347637.olean" "$1/OMAStatements/S_oeis_a347637.lean"' _ "$here"
while IFS= read -r module; do
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -o "$1/$2.olean" "$1/$2.lean"' _ "$here" "$module"
done < "$here/modules.txt"
