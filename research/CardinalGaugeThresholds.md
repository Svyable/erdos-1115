# Two exact cardinal thresholds for order-zero slow-growth counterexamples

**Written consequence of known analytic theorems; not yet Lean-checked.** Let C be the nonconstant order-zero entire functions with no path to infinity along which their modulus tends to infinity and whose total in-disk length, counting all visits, is O(radius). Define h_f(r)=log M_f(r)/(log r)^2 for r>1, and call any eventually positive φ with φ(r)→∞ a divergent gauge. We compare at infinity. Write b and d for the bounding and dominating numbers of eventual domination on ω^ω.

1. The least size of a family of gauges with no single f in C satisfying h_f=O(φ) for each gauge (with separate constants) is **b**. Every family of fewer than b gauges has a single witness meeting all gauges in little-o.
2. The least size of a reusable menu of functions f in C with some member meeting each divergent gauge is **d**, for either O or little-o.

The upper obstructions still hold using only smooth nondecreasing gauges bounded above by log r eventually. These statements do not determine the optimal overhead above linear length in terms of the maximum modulus.

## Inputs and proof

Hayman's [Theorem 1 and corollary](https://www.e-periodica.ch/cntmng?pid=com-001%3A1960%3A34%3A%3A11#page=3) imply that a nonconstant entire function with log M=O(log² r) grows in modulus along almost every ray. A ray has linear length. Hence for f in C, h_f is unbounded on every tail, though it need not tend to infinity. It is nonnegative eventually by the maximum-modulus principle and Liouville's theorem. Gol'dberg–Eremenko's [Theorem 1](https://www.math.purdue.edu/~eremenko/dvi/as-curves.pdf#page=2), in the order-zero strengthening imported here as `Erdos1115.order_zero_threshold`, supplies for every divergent ψ some f in C with h_f=O(ψ). No uniform big-O constant is required.

For each φ pick g_φ(k) so that φ(r)≥k² for r≥g_φ(k). A common eventual upper bound d for these thresholds may be taken strictly increasing. With ψ_d(r)=max({k:d(k)≤r}∪{0}), one has ψ_d(r)/φ(r)→0 individually: putting k=ψ_d(r), for sufficiently large r the gauge is ≥k². For fewer than b gauges an eventual upper bound exists and the analytic theorem at ψ_d supplies one simultaneous little-o witness. For the menu upper bound, choose one f_d for each d of an eventually dominating family of size d (the cardinal); the same comparison works for every φ.

For the converse, for a strictly increasing g with g(k)≥ceil(exp k), use the smooth gauge φ_g(r)=Σ_(k≥1) σ(r−g(k)), where σ is a fixed smooth nondecreasing cutoff, zero up to 0 and one from 1. It is a locally finite sum, diverges, and is ≤log r eventually. The implication φ_g(r)≥k ⇒ g(k)≤r follows because fewer than k summands could contribute before g(k). We may increase arbitrary eventual-order sequences to satisfy the strictness and growth requirements without making an unbounded family bounded and without losing domination. For each f choose increasing r_(f,k)→∞ with h_f(r_(f,k))≥k². If h_f=O(φ_g), then for sufficiently large k one has φ_g(r_(f,k))≥k, and therefore g(k)≤floor r_(f,k). A family of g of size b with no common eventual upper bound forbids any common f. If a menu of f meets every φ_g, the functions k↦floor r_(f,k) form a dominating family, requiring size at least d.

## Finite jets and scope

Conditional on the one-gauge compact-open density argument of [the separate finite-jet draft](https://github.com/Svyable/erdos-1115/pull/4), the fewer-than-b simultaneous little-o class is dense in every compatible finite-jet fiber: apply that argument to ψ_d and compose the comparisons. No jet result is needed for the two exact cardinal thresholds. These proofs share the eventual-domination method with the #514 comparison problem but count different objects; no novelty or registry claim.
