# Erdős Problem 1115: gate barriers and the length of asymptotic paths

A Lean 4 formalization, prepared in the layout of the
[Palomar](https://palomar-registry.org/) registry, of the geometric half of the
classical barrier argument for
[Erdős Problem 1115](https://www.erdosproblems.com/1115) (Hayman's Problem 2.41):
must an entire function of finite order have an asymptotic path whose length
$\ell(r)$ in $|z|<r$ is $O(r)$?

The answer is no. Gol'dberg and Eremenko (Mat. Sb. 1979, Theorems 1 and 2)
constructed counterexamples of every order, with $\log M(r)$ as small as
$\varphi(r)(\log r)^2$ for any $\varphi\to\infty$. On the positive side Hayman
(1960) and Piranian showed that $\log M(r)=O((\log r)^2)$ gives an asymptotic
straight ray. All of this is classical; no novelty is claimed.

## What is proved

With no `sorry` and only the standard axioms:

- `lengthInDisc_ge_of_gateBarrier`: if a continuous $f$ has $k$ alternating
  gate barriers at scale $R$ (on circles of radii $R\rho_j\in(2R,3R)$,
  $|f|\le1$ off a gate $\operatorname{Re}z>R\rho_j/2$ for even $j$ and
  $\operatorname{Re}z<-R\rho_j/2$ for odd $j$), then every asymptotic path whose
  tail starts in $|z|\le R$ spends time at least $2(k-1)R$ in $|z|<3R$.
- `no_linear_asymptotic_path_of_gateBarriers`: with barriers of arbitrarily
  many gates at arbitrarily large scales, no asymptotic path has
  $\ell(r)\le Cr$ for all large $r$.
- `erdos_1115_of_gateBarriers`: the exact Formal Conjectures statement
  `erdos_1115`, assuming one nonconstant entire function of finite order with
  gate barriers.

## What is not proved

**`erdos_1115` itself.** The missing step is the existence of a barrier
function: polynomials with $P(0)=1$ that are small on a disc-and-arcs compact
set (Runge's theorem, not in Mathlib), assembled into an order-zero infinite
product. `research/LITERATURE.md` checks that construction by hand.
`Target.lean` states `erdos_1115` verbatim with `sorry`; it is outside the
default build and outside `comparator.json`. Hayman's ray theorem and the sharp
Gol'dberg–Eremenko envelope are not formalized.

## Repository map

- `Challenge.lean`: the statements to audit. It imports only Mathlib.
- `Solution.lean`: the same declarations, proved.
- `Target.lean`: the open formalization target, `erdos_1115`, with `sorry`.
- `Erdos1115/Defs.lean`: definitions copied from Formal Conjectures, plus
  `GateBarrier` and `HasGateBarriers`.
- `Erdos1115/Gates.lean`: the proof development.
- `research/Audit.lean`: axiom audit; `research/LITERATURE.md`: sources and the
  hand check of the barrier construction.
- `comparator.json`, `formalization.yaml`: Comparator targets and metadata.

## Checks

```text
lake exe cache get
lake build
lake env lean research/Audit.lean
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
(cd docbuild && lake build Erdos1115:docs)
```

`lake comparator` needs Lean `v4.35.0-rc2` or later and `bwrap`.

## Submission

Not ready to submit as a solution of `erdos_1115`. Once the barrier function is
constructed and `erdos_1115` moves into `Challenge.lean`, read the
[Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
then [open the submission form](https://submit.palomar-registry.org/) with the
full 40-character commit SHA.

## Licence and credits

Apache-2.0. Definitions and the target statement come from Google DeepMind's
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures).
Three duration lemmas are adapted from `Svyable/erdos-514` (PR #16). Built from
the [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
starter. The proofs were developed with AI assistance from Claude and ChatGPT.
