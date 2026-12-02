# Submit the verified batch

The six-file branch is `remuonageru:oma/batch-erdos-selberg-spin-20261202`. At preparation it pointed to 1c13fd53346767da2a263a38d0c094e462871c86. Search for an existing PR with that exact head before creating one. Use the latest version of the branch if a verified contribution is added during the work window.

Download body.txt from this folder and run the following from an account authorized to open a pull request on the public project.

    gh pr create --repo lefttosolve2/open-math-agents --base main --head remuonageru:oma/batch-erdos-selberg-spin-20261202 --title '[batch] Erdős pentagon cuts, Selberg correlations and p-spin overlap' --body-file body.txt

The standalone forest identity already has a competing PR, #172100. The pebbling H4 proof requires @whiteblueman’s precise, unmerged parent. Both have separate reproduction links from the research session.
