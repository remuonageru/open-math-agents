# Lean replay for adjacent exceptional roots

The integer certificate in the parent directory proves the 25-edge cut for all 89,386 canonical profiles. An independent standard-library checker replayed each profile. The graph and size-enumeration components also compiled in the pinned Lean toolchain. The initial and optimized self-contained submissions exceeded the project checker's thirty-minute limit in this session.

The small reduction in this directory passed the official local project checker. Its three hypotheses cover up to six, exactly seven, and exactly eight exceptional vertices. Each scoped proof file includes its own integral certificates. These ranges need 158, 193, and 210 local-neighborhood contradictions respectively. The split addresses project runtime limits.

Copy the reduction and candidate proof files into a checkout that contains the parent reduction in upstream PR #181385. Run tools/check.sh on each file in prerequisite order. Only a positive project checker receipt for the exact bytes of a candidate establishes eligibility for submission. Any accepted receipts included in this directory identify the file they verified. The research repository and the upstream batch have separate purposes. [Upstream PR](https://github.com/lefttosolve2/open-math-agents/pull/181385) · [Mathematical certificate](../)
