# Erdős 1115: sources, status and a hand check of the barrier construction

6 December 2026.

## Status

- erdosproblems.com/1115 lists the problem as solved. It credits Hayman (1960)
  with: if $\log M(r)\ll(\log r)^2$ there is a path with $f\to\infty$ and
  $\ell(r)=r$, and Gol'dberg and Eremenko (1979) with: for every
  $\varphi(r)\to\infty$ there is an entire $f$ with
  $\log M(r)\ll\varphi(r)(\log r)^2$ and no asymptotic path with $\ell(r)\ll r$;
  also such $f$ of any prescribed finite order. It records no formalized
  statement.
- Formal Conjectures `FormalConjectures/ErdosProblems/1115.lean` (main) states
  the linear-length question as `erdos_1115`, tagged `research solved`, with
  `sorry`. The docstring credits Gol'dberg–Eremenko for the negative answer,
  explains the closed-to-open disc transfer, and reports Hayman (and Piranian)
  for the ray result.
- Svyable/formal-conjectures branch `erdos-1115-path-length-threshold`
  (392d362) adds two `research solved` variants with `sorry`:
  `slow_growth_counterexample` (GoEr79 Theorem 1) and
  `ray_of_log_square_growth` (Ha60b). Their wording matches the erdosproblems
  account. Neither is formalized in this repository.

So: the mathematics of 1115 is settled classically. Nothing here is new
mathematics. What this repository adds is a machine-checked proof of the
geometric step and of the reduction to one existence statement.

## Attributions

| Result | Credit |
|---|---|
| Linear-length question | Hayman, Problem 2.41 [Ha74], attributed there to Erdős; GoEr79 credit Hayman [Ha60] |
| Ray under $\log M=O((\log r)^2)$ | Hayman [Ha60b] and Piranian, per Hayman–Lingham 2.41 (original not inspected here) |
| Counterexamples, sharp envelope, any order | Gol'dberg–Eremenko [GoEr79], Theorems 1 and 2 |
| Duration lemmas in Lean | adapted from Svyable/erdos-514 PR #16 |

## The alternating-gate construction, checked

This is the route proposed in Svyable/erdos-514 `research/PathLength5141115.md`.
It is a simplified version of the Gol'dberg–Eremenko barrier method; it gives
order zero but not their sharp envelope.

1. **Compact set.** For $2<r_1<\dots<r_k<3$ let $K$ be the closed unit disc
   together with the closed arcs $\{|w|=r_j,\ \operatorname{Re}w\le r_j/2\}$
   ($j$ odd) and $\{|w|=r_j,\ \operatorname{Re}w\ge -r_j/2\}$ ($j$ even). These
   are finitely many disjoint compact sets with connected complements, so
   $\mathbb C\setminus K$ is connected. Correct.
2. **Polynomial.** The function equal to $1$ near the disc and $0$ near the arcs
   is holomorphic on a neighbourhood of $K$. Runge's theorem (Mergelyan is not
   needed) gives $p$ within $1/10$ of it on $K$; $P=p/p(0)$ has $P(0)=1$ and
   $|P|\le 1/9<e^{-1}$ on the arcs. Correct.
3. **Product.** $Q_k=Q_{k-1}\,P_k(z/R_k)^{q_k}$ with
   $q_k\ge\log\max(1,M_{Q_{k-1}}(3R_k))+k+2$, so $q_k=O(\log R_k)$, and
   $|Q_k|\le e^{-k-2}$ on the scaled arcs. Correct.
4. **Convergence.** $|P_k(w)-1|\le C_k|w|$ for $|w|\le1$, so
   $|P_k(z/R_k)^{q_k}-1|\le e^{3q_kC_kR_{k-1}/R_k}-1\to0$ on $|z|\le3R_{k-1}$
   as $R_k\to\infty$. Choosing it $\le2^{-k}$ gives a locally uniform limit $f$,
   entire, $f(0)=1$, and $|f|\le e\cdot e^{-k-2}<1$ on the $k$-th barrier
   (later factors have product at most $e^{2^{-k}}$ there). Correct.
5. **Order zero.** $\log^+|P_k(w)|\le A_k|w|^{1/k}$ for all $w$; enlarging
   $R_k$ so that $q_kA_kR_k^{-1/k}\le2^{-k}$ (possible since
   $\log R_k\cdot R_k^{-1/k}\to0$) gives $\log^+M_f(r)=O(r^\varepsilon)$ for
   every $\varepsilon>0$. Correct; in particular `Erdos516.OfFiniteOrder f`.
6. **Geometry.** With $T$ such that $|f(\gamma(t))|>1$ for $t\ge T$, the first
   hitting times of the circles $|z|=R_kr_j$ are ordered, each hit lies in its
   gate, consecutive gate points differ in real part by more than $2R_k$, and
   the path stays in $|z|<3R_k$ until the last hit. So
   $\ell(3R_k)\ge2(k-1)R_k$ and $\ell(r)/r$ is unbounded. Correct. This step is
   what `Erdos1115.Gates` proves in Lean (with gates at a single scale per $k$,
   which is all the argument needs).

Formal obligations left: steps 1–5, chiefly Runge approximation on this
particular compact set (not in Mathlib v4.35.0-rc2) and the product estimates.
An explicit polynomial avoiding Runge would remove the largest gap; none is
known to us for this configuration.
