# Erdős 1115 — quantitative asymptotic paths

**Status: exact-head CI passed at `02841ab` (run 48481073756: build, axiom audit, Comparator, Lean/NanoDa/con-ron replay); not yet a Palomar submission. Any successor commit needs its own exact-head CI, and submission authorization for the adapted proof (below) must be confirmed by the submitter.**

Erdős's precise linear-length question has a classical negative answer
(Gol'dberg–Eremenko, 1979). The broader request for the best possible
length estimate for each individual function is not asserted solved.

This repository deliberately builds on the earlier Apache-2.0 Lean
formalization by Codex and GPT-5.6 Sol in Boris Alexeev's collection.
See [NOTICE.md](NOTICE.md) and [the pinned upstream source](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1115.lean).
It is not an independent reconstruction of the imported analytic proof.
Other formalizations have also been reported, including the exact
upstream statement at [Left to Solve](https://lefttosolve.com/p/Erdos1115.erdos_1115).

## Targets

- The exact [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/ErdosProblems/1115.lean)
  `Erdos1115.erdos_1115` (negative linear-length question).
- The classical stronger order-zero threshold: for any divergent
  function \(\phi\), an entire nonconstant \(f\) of order zero with
  \(\log M_f(r)\le C\phi(r)(\log r)^2\) eventually, and no linear-length
  asymptotic path.

The imported theorem already gives near-threshold growth with finite
order. To establish order zero explicitly, cap the input by
\(\psi(r)=\min(\phi(r),\log r)\). It still diverges. The existing
pointwise construction estimate is bounded by
\(\exp((\log r)^3)\) for large \(r\), hence by \(\exp(r^a)\)
eventually for every \(a>0\). A constant absorbs the bounded-radius
region. The near-threshold estimate for the original \(\phi\) is
preserved.

The other new component bridges the imported speed-at-most-one model
to the exact upstream arc-length parametrization and ENNReal length.
It derives spatial escape from divergent values of the continuous
function and preserves all visits to each disc.

## Layout

- `Erdos1115/Imported/GoldbergEremenko.lean`: attributed original proof,
  namespace renamed, toolchain port.
- `Erdos1115/Statement.lean`: proof-free upstream definitions and propositions.
- `Erdos1115/Bridge.lean`: exact path-model transport.
- `Erdos1115/OrderZero.lean`: logarithmic cap strengthening.
- `Challenge.lean`, `Solution.lean`, `comparator.json`:
  independent declaration and definition comparison. Challenge is self-contained and imports only Mathlib; its definitions are identical to the proof-free Statement module.
- `Audit.lean`: standard-axiom checks.

## Verification

Pinned Lean and Mathlib v4.35.0-rc2 (Palomar's current minimum).
On Linux with bubblewrap:

    lake exe cache get
    lake build Solution
    lake env lean Audit.lean
    bash scripts/verify-comparator.sh

Challenge contains deliberate proof holes; the solution and imported
development do not. The verification gate requires all audited
declarations to use only propext, Classical.choice and Quot.sound,
and independent Lean, NanoDa and con-ron replay. A successful
compilation alone is not a successful Comparator check.

## References

- [Gol'dberg and Eremenko, Theorem 1, English translation](https://www.mathnet.ru/eng/sm2401),
  Math. USSR-Sb. 37 (1980), 509–533, [DOI](https://doi.org/10.1070/SM1980v037n04ABEH001989).
- [Hayman and Lingham, Research Problems in Function Theory](https://arxiv.org/abs/1809.07200),
  Problems 2.7 and 2.41.
- [Erdős problem 1115](https://www.erdosproblems.com/1115).
- [Related 514(ii) path-length research](https://github.com/Svyable/erdos-514/pull/16).

## Palomar

[Submission instructions](https://palomar-registry.org/how-to-submit)
and [submission form](https://submit.palomar-registry.org/).
Use a public immutable revision only after the full replay passes at that exact revision. Because the
substantive proof is adapted, the submitter must accurately describe
the relationship and satisfy Palomar's submission authorization
requirements, not claim first authorship of the imported proof.
Do not submit or assert author consent before it is established. Palomar explicitly requires the submitter to be responsible for the substantive formalization or have approval from someone who is. Apache-2.0 reuse alone is not a declaration of that relationship. See [policy section 4](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#4-confirm-that-you-are-authorised-to-submit).

The manually dispatched `Official Palomar mechanical preflight` workflow calls the registry's actual reusable verifier at a pinned pipeline revision in full mode. It requires the maintainer to confirm the authorization relationship explicitly. It is predictive, not a registry submission. Run it against the exact candidate commit after ordinary CI passes; inspect its mechanical report before using the submission form.
