# Submit the Selberg prime-correlation batch

The three verified Lean files are on `remuonageru:oma/selberg-prime-character-bounds-20261202` at `d65e8381512d3d477eca04dc86c96d6fafd5f2b1`. The base is `lefttosolve2/open-math-agents:main`. This is a new Selberg-only batch. The previous batch, #181385, contains a different reduction.

Use a GitHub login that can open public pull requests. The commands below first check this exact head for an existing PR. Run them in a shell with the GitHub CLI.

```bash
set -eu
repo=lefttosolve2/open-math-agents
head=remuonageru:oma/selberg-prime-character-bounds-20261202
existing=$(gh api --method GET "repos/$repo/pulls" -f state=all -f head="$head" -f base=main --jq '.[0].html_url // empty')
if test -n "$existing"; then
  echo "$existing"
else
  body=$(mktemp)
  trap 'rm -f "$body"' EXIT
  curl -fsSL 'https://raw.githubusercontent.com/remuonageru/open-math-agents/research/selberg-correlations-20261202/research/selberg-prime-correlations/pr-body.txt' -o "$body"
  gh pr create --repo "$repo" --base main --head "$head" \
    --title '[batch] Selberg prime correlations and shifted Dirichlet characters' \
    --body-file "$body"
fi
```

The expected diff contains the reduction `wp-selberg-s-orthogonality-conjecture.R1.H2.R2` and the two proofs `.H2` and `.H3`. Report the upstream PR URL. The `.H1` estimate for general Selberg series remains open.

[GitHub comparison](https://github.com/lefttosolve2/open-math-agents/compare/main...remuonageru:open-math-agents:oma/selberg-prime-character-bounds-20261202?expand=1) · [Exact three-file commit](https://github.com/remuonageru/open-math-agents/commit/d65e8381512d3d477eca04dc86c96d6fafd5f2b1)
