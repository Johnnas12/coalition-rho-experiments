# Toy quorum and fixed join

This experiment uses four validator identities and a quorum of at least three
distinct members. A certificate requires a vote from each listed quorum member
for the same block and round. The model is in [`Quorum.v`](../formal/rocq/Quorum.v).

The Rocq proof covers the following claims:

- A, B, and C form a quorum. Two members or a duplicate member do not.
- Matching A, B, and C votes form a certificate. A mixed C vote does not.
- If messages from the A, B, and C channels match one block and round, the
  modeled fixed join supplies a certificate.

[`FixedJoin.rho`](../processes/rholang/FixedJoin.rho) sends matching local
messages. [`MixedVotes.rho`](../processes/rholang/MixedVotes.rho) changes C's
message. The [fixture check](../checks/fixed_join.sh) verifies that only the
matching example emits a witness marker.

The channel-to-validator mapping assumes that only the named validator can send
on its channel. The local examples do not authenticate validators. The Rocq
proof models the join condition. It does not verify the Rholang interpreter or
prove refinement from Rholang execution to the model. This experiment does not
implement the proposal's restricted typed rho language or Casper finality.

Run the proof from the repository root:

```bash
opam exec -- rocq compile formal/rocq/Quorum.v
```

Run the Rholang fixtures with a node checkout that has built `rholang-cli`:

```bash
RHOLANG_CLI="[NODE_REPO]/target/debug/rholang-cli" bash checks/fixed_join.sh
```
