# Compact-open density and finite-jet interpolation of long-path counterexamples

Research note, 2026-12-06. Developed with ChatGPT under Sven Hardy Benson's
direction. **Written proof; not yet Lean-formalized or independently reviewed.**
This is a consequence of the classical Gol'dberg–Eremenko existence theorem,
not a new proof of Erdős #1115. Priority for this consequence is unverified.

## Result

Write L_gamma(r) for the total length of an arc-length-parametrized
curve inside the open disk `|z| < r`, counting repeated visits exactly as in
`Erdos1115/Statement.lean`. Call an entire function bad if it is nonconstant
and every arc-length path on which its modulus tends to infinity fails
`L_gamma(r) = O(r)`. (No assertion about finite asymptotic values is made.)

**Theorem.** Fix any real function phi with phi(r) tending to +infinity.
For every entire function g, compact set K in C, epsilon > 0, distinct
points z_1,...,z_s in C, and positive integers m_1,...,m_s, there exists a
bad entire function F of order zero such that

* sup_{z in K} |F(z)-g(z)| < epsilon (equivalently a uniform error < epsilon);
* F^(j)(z_i) = g^(j)(z_i) for 0 <= j < m_i, for all i;
* log M_F(r) = o(phi(r) (log r)^2) as r tends to infinity.

In particular, the near-threshold bad functions are dense in the
compact-open topology, and dense in every nonempty affine subspace defined
by finitely many Taylor coefficient constraints. Any finite compatible
jet prescription can be realized (take g to be a Hermite interpolating
polynomial). The approximating bad function can always be chosen as a
polynomial of an affine rescaling of a **single** classical bad function
chosen using phi alone.

## 1. Exact invariance of the obstruction

Let f be nonconstant entire, A(z)=az+b with a nonzero, lambda=|a|,
and let P be a nonconstant complex polynomial. Set F=P o f o A.

If gamma is arc-length-parametrized on nonnegative time, define

    eta(s) = A(gamma(s/lambda)),  s >= 0.

Extend eta constantly to negative time if necessary. For every partition of
a nonnegative time interval, its sum of displacements is lambda times the
sum for the corresponding partition of the rescaled interval of gamma.
Taking suprema proves the exact arc-length condition for eta. The inverse
construction uses A^{-1} and the reciprocal scaling of time.

For R>|b|, triangle inequalities and the substitution s=lambda*t in
Lebesgue measure give

    lambda L_gamma((R-|b|)/lambda)
        <= L_eta(R)
        <= lambda L_gamma((R+|b|)/lambda).

These inequalities use the complete visit sets, not just the part before
first exit. They hold also for extended nonnegative lengths. Thus
L_eta(R)=O(R) if and only if L_gamma(r)=O(r). In fact, the limsup and
liminf of the length divided by radius are each invariant (allow +infinity):
divide by R, set u=(R +/- |b|)/lambda, and note lambda*u/R -> 1.

A nonconstant polynomial is proper: |P(w)| -> infinity as |w| -> infinity,
by dominance of its leading term. Conversely, bounded |w| implies bounded
|P(w)| by continuity on compact disks. Hence, along any curve,
|P(f(A(gamma(t))))| -> infinity if and only if
|f(A(gamma(t)))| -> infinity. Positive linear rescaling of time does not
change these limits. The transformation gives a bijection of the
nonnegative-time asymptotic paths (up to their irrelevant negative-time
extensions) and preserves the existence or nonexistence of a linear
length bound. F is nonconstant by the open mapping theorem and the fact
that P is nonconstant. Consequently F is bad if and only if f is bad.

## 2. Growth budget

Use the Gol'dberg–Eremenko theorem (see the reference below, or
`Erdos1115.order_zero_threshold` in this repository) with

    psi(r) = sqrt(max(1, phi(r))).

This tends to infinity even if phi is not monotone, and psi(r)/phi(r)
tends to zero. Obtain a nonconstant order-zero bad entire f with
log M_f(r) <= C psi(r)(log r)^2 eventually, C>0.

For any A as above with 0<|a|<=1/2, there is a radius beyond which
|az+b|<=r for all |z|<=r. The maximum modulus principle gives
|f(A(z))| <= M_f(r) for |z|<=r, with no need to compare phi at two
different radii. If P has degree d>=1 and B is the sum of the absolute
values of its coefficients, enlarged to be at least 1, then

    |P(w)| <= B max(1, |w|)^d,
    log M_F(r) <= log B + d max(0, log M_f(r)).

A nonconstant entire function has M(r) tending to infinity
(monotonicity and Liouville's theorem), so the right-hand side is
O(psi(r)(log r)^2) and the left-hand side is eventually nonnegative.
Dividing by phi(r)(log r)^2 proves the asserted little-o bound.

Order zero follows independently from the order-zero bound on f: for
each alpha>0, there exists c_alpha>0 with
|f(w)| <= c_alpha exp(|w|^alpha). Thus for large r,

    log M_F(r) <= log B + d max(0, log c_alpha + r^alpha).

Taking alpha=beta/2 for any beta>0 absorbs d and the constants into
r^beta eventually, and a larger multiplicative constant handles the
bounded disk. This yields the exact order-zero convention of
`SlowGrowthStatement`. The usual entire-function order is zero too.

## 3. Simultaneous approximation and exact jets

Pick a regular point b of f: f'(b) != 0, which exists since f is
nonconstant. Put w0=f(b). The holomorphic inverse function theorem
provides an open neighborhood U of b and an inverse h on a disk
D(w0,delta), delta>0, with h(f(z))=z when z belongs to U and f(z)
belongs to this disk.

Choose R>0 with K and every z_i in |z|<R. By continuity at b choose
a nonzero with |a|<=1/2 sufficiently small that A maps the closed
R-disk into U and f(A(z)) lies in the closed disk
|w-w0|<=delta/2 there. Write u=f o A. On the R-disk u is injective
and has nonzero derivative, since it has holomorphic inverse
(h(w)-b)/a on its image.

On D(w0,delta) define

    H(w) = g((h(w)-b)/a).

It is holomorphic, and H(u(z))=g(z) for |z|<=R. Set w_i=u(z_i);
these points are pairwise distinct and in the smaller disk.

By polynomial Hermite interpolation (or the Chinese remainder
theorem in C[w]) there exists a polynomial P0 with
P0^(j)(w_i)=H^(j)(w_i) for 0<=j<m_i. Define

    Q(w) = product_i (w-w_i)^m_i,
    J(w) = (H(w)-P0(w))/Q(w).

If there are no constraints, use P0=0 and Q=1. In all cases J extends
holomorphically across every w_i by Taylor's theorem, and hence is
holomorphic throughout D(w0,delta).

Taylor polynomials T_N of J about w0 converge uniformly to J on the
closed delta/2 disk. Therefore P_N=P0+Q*T_N converges uniformly to
H there, and all its prescribed derivatives agree with those of H.
Choose N with the uniform error < epsilon/2. If necessary, add a
nonzero sufficiently small multiple of Q(w)(w-w0) to P_N when P_N
is constant: this gives a nonconstant P, preserves the jets, and
keeps the uniform error < epsilon. If P_N is already nonconstant,
take P=P_N.

Set F=P o u. The uniform approximation on K follows from
u(K) being in the smaller disk and H o u=g there. For each i,
P-H has a zero of multiplicity at least m_i at w_i; composing with
u, which is holomorphic near z_i and maps z_i to w_i, proves that
F-g has a zero of multiplicity at least m_i at z_i. Thus all
specified derivatives agree exactly, not merely approximately.

Sections 1 and 2 now supply badness and growth. This proves the theorem.

## 4. Topological consequence and limitations

For fixed phi, the near-threshold bad class is dense even within each
nonempty finite-jet fiber of the space of entire functions. The
opposite class (nonconstant entire functions admitting a linear-length
asymptotic path) is also dense in each such fiber: Taylor polynomial
approximation followed by the same Hermite correction argument, now
applied directly to g on a disk containing K and the interpolation
points, yields a nonconstant polynomial with the required data and
accuracy. For a nonconstant polynomial, the ray gamma(t)=t for t>=0
has |gamma(t)|=t, length r inside the radius-r disk for r>0, and
|P(t)| -> infinity. Such polynomials also have order zero and meet
the stated little-o growth budget.

In particular, the path-existence property is neither relatively open
nor relatively closed in any such fiber restricted to nonconstant entire
functions, including the subspace obeying the stated growth budget and
order-zero condition. This is a density statement only: it does not
establish Baire genericity, density under global weighted norms, or a
sharp per-function length estimate. The original existence theorem
remains entirely credited to Gol'dberg and Eremenko.

## 5. Lean follow-up (not claimed completed)

Keep this out of the existing comparator and imported proof. A separate
module can first establish the affine path and visit-set identities,
including the extended-measure cases, and the polynomial properness
equivalence. The approximation layer then needs local complex inverses,
finite Hermite interpolation, removable Taylor quotients and uniform
Taylor approximation on a smaller disk. Check availability of those
Mathlib APIs against the pinned toolchain before choosing a formalization
strategy. None of these new claims have undergone kernel replay.

## Sources and provenance

* A. A. Gol'dberg and A. Eremenko, *On asymptotic curves of entire
  functions of finite order*, Theorem 1, Math. USSR-Sb. 37 (1980),
  509–533: https://doi.org/10.1070/SM1980v037n04ABEH001989
  (https://www.mathnet.ru/eng/sm2401).
* Exact path/length conventions: [Statement.lean](../Erdos1115/Statement.lean).
* Existing order-zero wrapper: [OrderZero.lean](../Erdos1115/OrderZero.lean).
  See [NOTICE.md](../NOTICE.md) for attribution of the imported Lean
  development. No imported proof is copied or modified by this note.
* https://www.erdosproblems.com/1115

The deduction above uses the classical existence result as a black box and
standard complex analysis; it does not depend on details of the imported
construction. No claim of literature priority or Palomar authorization
is made.
