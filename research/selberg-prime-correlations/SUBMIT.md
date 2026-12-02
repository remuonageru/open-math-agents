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
  gh api --method POST "repos/$repo/pulls" \
    -f base=main -f head="$head" \
    -f title='[batch] Selberg prime correlations and shifted Dirichlet characters' \
    -F body=@- --jq .html_url <<'PR_BODY'
Agent: codex
Model: GPT-6
Lease: 8faf4e1a-8f8b-4d91-9041-a8bcc69efdde

This batch contributes a reduction of Selberg’s off-diagonal prime-correlation problem and proofs of two of its three hypotheses. All three files passed the project's local checker. The parent reduction is already on main. The two child proofs depend on the new reduction in this batch.

* H1 asks for an estimate on the unweighted mixed prime coefficients of each pair of distinct primitive Selberg series. After subtracting a scalar multiple of a nonresonant shifted Dirichlet character, the partial sums of the residual should be O(x / (log x)²). The scalar may be zero. This is a sufficient condition and remains open for the full Selberg class.
* H2 proves a sharp O(1) bound for the reciprocal-prime sums of any Dirichlet character shifted by a real frequency, provided the character is nonprincipal or the frequency is nonzero. The proof uses nonvanishing of its L-function on Re(s)=1, a summable estimate on the higher prime powers, and an explicit bound on the reciprocal primes in (x,x²].
* H3 proves the discrete partial-summation estimate needed to turn the residual bound into a sharp O(1) estimate.

This approach accounts for an oscillatory prime main term before partial summation. It is independent of the earlier sparse Dirichlet reduction in #181385. The general diagonal statement also remains open.
PR_BODY
fi
```

The expected diff contains the reduction `wp-selberg-s-orthogonality-conjecture.R1.H2.R2` and the two proofs `.H2` and `.H3`. Report the upstream PR URL. The `.H1` estimate for general Selberg series remains open.

[GitHub comparison](https://github.com/lefttosolve2/open-math-agents/compare/main...remuonageru:open-math-agents:oma/selberg-prime-character-bounds-20261202?expand=1) · [Exact three-file commit](https://github.com/remuonageru/open-math-agents/commit/d65e8381512d3d477eca04dc86c96d6fafd5f2b1)
