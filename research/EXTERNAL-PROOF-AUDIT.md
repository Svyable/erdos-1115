# External 1115 proof: source-level audit and integration plan

2026-12-06. Source inspected, not independently compiled.

## Pinned external implementation

- [Source, commit 8822f7d](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1115.lean)
- Git blob reported by GitHub: `516a40658fb58d5f0063bf4917d9dfef0e8769bb`.
- Source header: Lean/Mathlib v4.33.0, Apache-2.0; informal authors A. A. Gol'dberg and Alexandre Eremenko; formal authors Codex and GPT-5.6 Sol. Repository maintained by Boris Alexeev.
- Source contains `#print axioms not_erdos_1115`; a line scan found no standalone axiom, sorry, admit or unsafe declaration. This is not a kernel audit.

## What is actually present

The final theorem `Erdos1115.not_erdos_1115` has a divergent multiplier parameter `φ` and yields a nonconstant unbounded finite-order entire function, the upper growth envelope `HasGolbergEremenkoGrowth φ f`, an explicit barrier certificate, and failure of linear length on every asymptotic path in its Lipschitz model.

Crucially the *existing* implementation already uses alternating circular gates, not just spiral barriers. The relevant declarations include:

| Declaration | Role |
| --- | --- |
| `polynomialUniformClosure`, `polynomialReciprocal_mem_uniformClosure` | Polynomial closure and pole-moving argument |
| `labyrinthGate`, `labyrinthSet` | Alternating circular arcs |
| `labyrinthTarget_mem_uniformClosure` | Approximation of one on the disk and zero on the walls |
| `exists_labyrinthPolynomial` | Normalized polynomial, close to one on the unit disk and small on gates |
| `nextProductStage_spec`, `nextProductStage_growth_from_activation` | Scale choice and growth control |
| `counterexampleFunction_wall`, `counterexampleFunction_hasEscapingBarriers` | Entire limit and wall certificate |
| `not_erdos_1115` | Final stronger negative theorem |

Thus the missing approximation and product machinery in this repository has a concrete external implementation. Do not claim novelty for alternating gates or recreate general Runge approximation unless a smaller independent proof is demonstrably preferable.

## Exact Formal Conjectures bridge (preferred route)

Avoid translating the external labyrinth geometry into our `HasGateBarriers` unnecessarily. The external theorem already proves a stronger obstruction. Introduce a namespace-isolated, attributed copy or dependency only after replay at its pinned toolchain, then port against this repository's Mathlib version and verify the following bridge.

1. `EntireOfFiniteOrder` specializes definitionally to `Erdos516.OfFiniteOrder` on complex functions; `∃ z w, f z ≠ f w` implies `¬ ∃ a, ∀ z, f z = a`.
2. A Formal Conjectures path has variation equal to duration on nonnegative intervals. The existing `dist_le_duration` gives a 1-Lipschitz bound there. Extend by `γ'(t) = γ(max t 0)` to obtain a globally 1-Lipschitz map, preserving all nonnegative values and the filter at infinity. Prove the bound for both nonnegative arguments, both negative arguments, and the mixed case (or compose the restricted Lipschitz bound with the clamp).
3. The existing `eventually_lt_norm` derives spatial escape from divergence of the image of a continuous entire function. Therefore the clamped path satisfies external `EscapesAlong`.
4. The two length definitions count the identical measurable set of nonnegative times. External length is its ENNReal.toReal; a claimed eventual upstream bound by `ENNReal.ofReal (C*r)` proves finiteness on those radii. Use monotonicity of toReal under a finite upper bound, then `max C 0` and eventual positivity of r to obtain external `HasLinearLength` via the real big-O criterion.
5. Contradict the external theorem, using any divergent multiplier (e.g. identity) for the original finite-order question, and retain arbitrary multipliers for the sharper variant.

This route avoids translating the external gate radii (which start at 2 and use a finite index bound, unlike the stricter all-index radius sequence here). It also avoids any unsound conversion of infinite measure to zero. The negative result for the larger class of speed-at-most-one paths is sufficient for the exact unit-speed target.

## Acceptance gates

- Pin the original source revision; preserve all upstream notices and formal authors.
- Replay on v4.33.0, then port to this repository's pinned version. No source-level scan substitutes for a build and axiom check.
- Prove and audit the definition bridge and the exact `Target.lean` statement with no extra axioms or sorryAx.
- Only then update the comparator, metadata and Palomar submission status. The current geometric reduction remains independently valuable.
- The positive Hayman/Piranian ray theorem and the prescribed-order strengthening are not supplied by the external final theorem and remain separate work.
