#!/usr/bin/env bash
set -eu
src=$(cd "$(dirname "$0")" && pwd)
project=${1:?Pass the path to the pinned formal-conjectures checkout with Mathlib installed.}
expected=9097e2f90e66d2f6244209cb1c07f7120d17ec53
if test "$(git -C "$project" rev-parse HEAD)" != "$expected"; then
  echo "This proof packet uses formal-conjectures $expected." >&2
  exit 1
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp -R "$src/OMAStatements" "$build/"
cp "$src/CharacterPairs.lean" "$src/CharacterMoments.lean" "$src/Model.lean" "$build/"
cp "$src/MixedEuler.lean" "$build/"
cd "$project"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  name=OMAStatements/S_wp_selberg_s_orthogonality_conjecture
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean"
  for m in CharacterPairs CharacterMoments Model; do
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean"
  done
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false MixedEuler.lean
' _ "$build"
