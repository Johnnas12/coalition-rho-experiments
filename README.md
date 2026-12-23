# Coalition rho experiments

Read [*Proof-Carrying Consensus for F1R3FLY*](https://raw.githubusercontent.com/F1R3FLY-io/publications/d7c3ef0fd189774a4f67377c0ae3ea001ee85f4c/consensus-types/F1R3FLY_Proof_Carrying_Consensus_Proposal.pdf) first. This research proposal sets out the coalition logic, proof evidence, rho-process interpretation, and verification obligations that frame the experiments. Its mechanization and compiler refinement remain proposed work.

The companion [*Proof-carrying consensus: two case studies*](https://raw.githubusercontent.com/F1R3FLY-io/publications/d7c3ef0fd189774a4f67377c0ae3ea001ee85f4c/consensus-types/F1R3FLY_Consensus_Case_Studies.pdf) applies that framework to Cordial Miners and Avalanche-family Snowman. It recommends beginning with Cordial Miners under eventual synchrony, then treating Snowman's probabilistic safety as a separate proof obligation.

The [Python sanity checks](python-sanity/README.md) are finite examples and simulations associated with this research. They are useful for exploring claims and counterexamples; they do not establish that a deployed consensus protocol is correct.

## Paper provenance

The reference PDFs are hosted in [`F1R3FLY-io/publications/consensus-types`](https://github.com/F1R3FLY-io/publications/tree/d7c3ef0fd189774a4f67377c0ae3ea001ee85f4c/consensus-types) at revision `d7c3ef0fd189774a4f67377c0ae3ea001ee85f4c`. The proposal's SHA-256 is `429d7a8b431c52d24c2085ced24f5f18f541f57c18fd3f92b4a556d542333bae`; the case studies' SHA-256 is `20c293dc81a278d1b2936b8904550aaacac40c8fd4dc74eab99b368c6992168d`. The source repository is published under [CC0 1.0](python-sanity/SOURCE_LICENSE); both PDFs credit F1R3FLY.IO research as their author. Local copies in `papers/` are ignored by Git.

## Local proof experiment

The [toy quorum experiment](docs/toy-quorum.md) contains a Rocq quorum model,
two Rholang join fixtures, and a shell check. It demonstrates a fixed join under
stated assumptions. It does not verify the Rholang interpreter or certify a
consensus protocol. The upstream Python sanity checks remain unchanged.

The first [compilation stage](formal/rocq/Compiler.v) turns a proved quorum
derivation into a typed join representation. Rocq proves the join's certificate
condition. A Rocq renderer generates the Rholang fixtures. A refinement proof
and Rust lowering remain future work.

### Run the experiment

From this repository root, check the Rocq proofs and regenerate both Rholang
files:

```bash
bash checks/proof.sh
bash checks/generate.sh processes/rholang
```

Build `rholang-cli` in a node checkout. Replace `[NODE_REPO]` with that
checkout's path, then run both generated processes:

```bash
RHOLANG_CLI="[NODE_REPO]/target/release/rholang-cli" bash checks/fixed_join.sh
```

The check expects one witness from `FixedJoin.rho` and none from
`MixedVotes.rho`.

The [one-shot transition model](formal/rocq/Semantics.v) proves that an emitted
witness has a certificate and that a modeled run emits at most one witness.
