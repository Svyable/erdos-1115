# Attribution and source integrity

The repository's Apache-2.0 license applies to the original additions.
The following third-party materials retain their original attribution
and license.

## Imported analytic proof

- Source: https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1115.lean
- Repository maintainer: Boris Alexeev (plby).
- Original file explicitly names Codex and GPT-5.6 Sol as formal authors;
  A. A. Gol'dberg and Alexandre Eremenko as informal authors.
- Original header explicitly grants Apache-2.0. It is retained.
- Changes: namespace renamed to Erdos1115Imported, provenance note added,
  target Lean/Mathlib moved from v4.33.0 to v4.35.0-rc2. Any proof repairs
  for this port must be tracked in commit history.
- Destination: Erdos1115/Imported/GoldbergEremenko.lean.
- This is an adaptation, not a new independent formalization or a claim
  of the original authors' approval.

## Upstream statements

Erdos1115/Statement.lean adapts the definitions and theorem from
Formal Conjectures at commit 7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc:
https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/ErdosProblems/1115.lean
and the OfFiniteOrder definition in 516.lean.
Copyright The Formal Conjectures Authors; Apache-2.0.

The new bridge and order-zero cap proof were developed with ChatGPT
under Sven Hardy Benson's direction. The verification script and
manifest are adapted from Svyable/erdos-514 (Apache-2.0).

Port repair: Mathlib v4.35.0-rc2 renamed the explicit type argument of `summable_geometric_of_norm_lt_one` from `K` to `R`. No mathematical step is changed.
