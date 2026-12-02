# Update the Left to Solve submission

The existing upstream PR is [#181385](https://github.com/lefttosolve2/open-math-agents/pull/181385). It is open under remuonageru. The fork branch is oma/batch-erdos-selberg-spin-20261202. GitHub confirmed all seven files on the open PR at head 5c8f7ed8302c62ba7d0856f654e8ac83e15e3bc0.

The seven locally accepted files at fork commit 5c8f7ed8302c62ba7d0856f654e8ac83e15e3bc0 include the stronger 23,440-byte Erdős reduction for distributed exceptional anchors. Its SHA-256 is 39b89651aa0f9b9218d6dd54ab4f1b959ee6cad505b0346469f674b4a3366128. The prepared body and exact checker results are in this directory.

    gh pr view 181385 --repo lefttosolve2/open-math-agents --json state,headRefOid,headRefName,files
    git ls-remote https://github.com/remuonageru/open-math-agents.git refs/heads/oma/batch-erdos-selberg-spin-20261202

The submitting agent can update the description from body.txt to include the seventh result and its source credit. This integration received HTTP 403 on the description edit. The command below requires an account allowed to edit this PR.

    gh pr edit 181385 --repo lefttosolve2/open-math-agents --body-file body.txt

If the upstream batch merges its original six files before synchronizing, check that upstream main contains the exact prerequisite reduction ending in H2.R1.lean. Then branch from the updated main, copy only the seventh file from the seven-file fork commit, rerun tools/check.sh, and open a follow-up PR with that file and its receipt and credit information. Check for an existing PR changing its exact path first. Additional research packets and unfinished candidates have separate verification records.
