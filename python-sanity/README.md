# Consensus sanity checks

This directory collects the executable Python models and finite checks that
accompany the consensus-type publications. The checks use only the Python
standard library.

Run an individual check from this directory, for example:

```sh
cd python-sanity
python3 paxos_small_check.py
python3 cordial_witness.py
python3 extract_codes.py
```

`herd.py` and `swarm.py` run larger seeded Monte Carlo workloads and take
longer than the finite checks.

## Provenance and credit

The Python files are verbatim copies from the `consensus-types` directory of
the [F1R3FLY.io publications repository](https://github.com/F1R3FLY-io/publications/tree/d7c3ef0fd189774a4f67377c0ae3ea001ee85f4c/consensus-types)
at revision `d7c3ef0fd189774a4f67377c0ae3ea001ee85f4c`, authored by Lucius Meredith.
That source repository dedicates the work to the public domain under CC0 1.0;
the source license is preserved in [SOURCE_LICENSE](SOURCE_LICENSE).

Original source locations:

- `cordial_witness.py`
- `graded_poll.py`
- `herd.py`
- `paxos_small_check.py`
- `swarm.py`
- `generalized-channels/channel_model.py`
- `temporal-error-correction/temporal_decoder.py`
- `error-correction-codes/extract_codes.py`

The source also contains an identical copy of `cordial_witness.py` under
`error-correction-codes/`; it is included here only once, alongside
`extract_codes.py`, which imports it.
