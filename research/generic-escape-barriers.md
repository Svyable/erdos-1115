# Generic escape-path obstructions, arbitrary profiles, and dense near-threshold certificates

Research note, 2026-12-07. Developed with ChatGPT under Sven Hardy Benson's direction.
Written proofs only; not independently reviewed or Lean-checked. Literature priority
is not established. The finite-order existence input is the credited
Gol'dberg–Eremenko construction, not a new resolution of #1115.

## 1. Statements

Let H be the space of entire functions with the compact-open topology and J a
nonempty affine fiber specified by finitely many compatible point jets (the
unconstrained case is allowed). Let L_gamma(r) denote the repository's total
arc-length visit measure in the open disk of radius r.

**A (arbitrary profiles, unrestricted growth).** For every countable family
of functions h_j:(0,infinity) -> (0,infinity), finite-valued but not necessarily
monotone or continuous, there is a dense G_delta in J whose members are nonconstant,
have no finite asymptotic value, and satisfy the following simultaneous conclusion:
there is a sequence r_n -> infinity, depending on f but NOT on the path, such
that for every locally rectifiable spatially escaping curve gamma with
liminf |f(gamma)| > 1, and each j,

    L_gamma(r_n) / h_j(r_n) -> infinity.

In particular the conclusion holds for every asymptotic path to infinity.

**B (near-threshold growth).** Fix phi(r) -> infinity and let X be the subspace
of J consisting of nonconstant order-zero entire functions satisfying
log M_f(r) = o(phi(r)(log r)^2). There is a dense G_delta relative to X whose
members have a common sequence of radii (for each f) with
L_gamma(r_n)/r_n -> infinity for every spatially escaping locally rectifiable
gamma with liminf |f(gamma)| > 1. The linear-path class is dense but meagre in X.
The density assertion here is an explicit construction, NOT an invocation
of Baire's theorem for X. In fact X is meagre in itself (Section 6).

These results distinguish unrestricted topology from fixed growth.
A does not claim that arbitrary profiles are attainable at finite order.

## 2. Finite certificates and geometry

Call a compact set S a certificate with parameters 0<i<o and c>0 if every
arc-length-parametrized spatially escaping curve starting at any nonnegative
time t0 with |gamma(t0)|<i, and avoiding S thereafter, has L_gamma(o)>=c.
This is the geometric condition in the imported IsLengthBarrier, expressed
with the exact extended visit measure of Statement.lean. One can equally
use locally rectifiable curves and count length with multiplicity; a
spatially escaping locally rectifiable curve admits arc-length
reparametrization, after collapsing constant intervals.

For T>0 and integer k>=2, take k increasing radii

    rho_l = T(2 + l/(k+1)),  l=0,...,k-1,

and the closed circular arcs

    S_l = { |z|=rho_l : (-1)^l Re z <= rho_l/2 }.

Their union S is compact and contained in the closed annulus [2T,3T)
(strictly below the outer radius). It is a certificate (2T,3T,2T(k-1)).
Indeed, choose the first time after t0 at which the curve reaches the
outer radius 3T. Before that time it crosses all k circles, in increasing
order of first hitting times. Avoiding S forces the real parts of these
crossings to alternate between >rho_l/2 and <-rho_l/2. Each pair of
successive crossings has distance at least 2T. All intervals between
crossings lie strictly inside the outer disk, are disjoint except at
endpoints, and their elapsed arc-length times sum to at least 2T(k-1).
Later visits to the disk can only increase the measure. This proof needs
no monotonicity of the curve's radius.

If the curve eventually has |f(gamma)|>1 and sup_S|f|<1, then for sufficiently
remote certificates the curve starts inside i at a single fixed t0
chosen after the last possible low-value visit. Every such certificate
therefore supplies its entire cost simultaneously to every eligible curve
(the threshold index can depend on the curve).

For a positive finite function H_n on radii define the open set U_n in H
by existence of a compact certificate (S,i,o,c) with i>n, o>n,
c>n H_n(o) and sup_S |f|<1. For fixed witness S the last condition is open
in the compact-open topology; an arbitrary union of these sets is open.
Membership in all U_n allows a choice of witnesses with i_n,o_n>n.
Then for any eligible curve, eventually L_gamma(o_n)>n H_n(o_n).
No measurable selection or path-dependent choice of witness is required.
If desired pass to a strictly increasing subsequence of outer radii.

## 3. Proof of A

Take H_n(r)=max(1,h_1(r),...,h_n(r)). Each U_n is dense in J, even
by polynomials in J. To see this, fix a target g in J and a compact-open
neighborhood. Enclose the compact set and every interpolation node in
a closed disk D. Choose T sufficiently large that 2T>n and the arcs
in Section 2 are disjoint from D. The radius 3T is now fixed, so choose
k with 2T(k-1)>n H_n(3T). The compact set K=D union S has connected
complement: each of the finitely many concentric incomplete circles
has an open angular gap, so from any point outside K one can move
within successive annular regions through these gaps to infinity.
The disk D introduces no bounded complementary component (it may be
chosen centered at zero).

Prescribe g on D and 0 on S. This piecewise function G is holomorphic
on a neighborhood of K, since the two compact parts are separated.
Polynomial approximation on K follows from Runge's theorem. To preserve
jets exactly, take a Hermite polynomial P0 for the prescribed data and
Q(z)=product (z-z_i)^m_i (Q=1 if there are no nodes). Approximate
(G-P0)/Q on K by a polynomial T0: its apparent singularities at the
nodes are removable. Then P0+QT0 has exactly the jets and approximates
G as accurately as required. If constant, a sufficiently small nonzero
multiple of Q(z)z makes it nonconstant without changing the jets or
the strict approximation inequalities. In particular sup_S|P|<1.
This proves density.

For completeness, the open sets V_n consisting of functions with
some radius R>n on which min_{|z|=R}|f(z)|>n are also dense in J.
Start with a jet-preserving polynomial p approximating g on D,
choose R larger than the radius of D and n, and add a term
a Q(z) z^N. For R greater than all node moduli, min_{|z|=R}|Q(z)|>0.
Choose a so that |a| max_D |Q(z)z^N| is smaller than the allowed
error while |a| min_{|z|=R}|Q(z)z^N| exceeds n+max_{|z|=R}|p(z)|.
This is possible for large N because R/r_D>1 (take r_D>0).
This keeps the jets and guarantees the strict circle bound by the
reverse triangle inequality. Openness again follows by compactness.
Every spatially escaping curve crosses all sufficiently large such
circles, so membership in every V_n excludes every finite asymptotic
value, whether or not its path is rectifiable.

The jet evaluations are continuous by Cauchy's integral formula, so
J is a closed affine subspace of the complete metrizable space H,
and is Baire. Thus intersection_n(U_n intersect V_n) is dense G_delta.
Its members cannot be constant by the V_n conditions. The certificates
give the common sequence and arbitrary countably many profile bounds,
as claimed. The conclusion about infinity paths uses continuity of f:
if |f(gamma)| -> infinity, then |gamma| -> infinity because f is
bounded on each compact disk.

## 4. Bounded walls at order zero: proof of B

Use the existing classical construction with the divergent budget

    psi(r)=min(log r, sqrt(max(1,phi(r))))    (r>1),

extended arbitrarily to smaller r. The construction provides a
nonconstant entire f, log M_f(r)<=C psi(r)(log r)^2 eventually,
and compact walls S_m with |f|<=1 on S_m, inner radii i_m -> infinity,
outer radii o_m -> infinity and certificate costs c_m/o_m -> infinity.
The concrete certificates are exactly the alternating gates of Section 2;
see counterexampleFunction_hasEscapingBarriers and
counterexampleFunction_wall in the attributed imported proof. The growth
cap gives order zero by log M_f(r)=O((log r)^3) and the square-root cap
gives little-o of phi(r)(log r)^2. This uses the classical construction
as an input, not a claim to reproduce its analytic proof.

We strengthen the approximation argument of density-finite-jets.md:
in addition to local approximation and exact jets, preserve a UNIFORM
strict bound on every transformed wall. Pick a regular point b of f
with |f(b)|>3. Such points exist by Liouville and isolated zeros of f'.
Choose a local inverse h on a small disk centered at w0=f(b), whose
closure is disjoint from the closed unit disk. For the target g in J
and the compact set and nodes contained in |z|<=R, take A(z)=az+b
with 0<|a|<=1/2 small enough that u=f o A maps this R-disk
injectively into a smaller closed disk D1 inside the inverse domain.
The function H(w)=g((h(w)-b)/a) is holomorphic near D1 and H o u=g
on the R-disk. Its jet interpolation nodes w_i=u(z_i) are distinct.

On D1 prescribe H and on D0={|w|<=1} prescribe 0. The two closed disks
are disjoint, have connected-complement union, and the prescription
is holomorphic on a neighborhood of the union. Apply precisely the
Hermite quotient and Runge argument from Section 3, now in the w
variable with nodes w_i, to find a nonconstant polynomial P satisfying
the exact H jets, local error < epsilon and sup_D0 |P|<1/2.
Then F=P o f o A approximates g and has the prescribed jets, as
explained in density-finite-jets.md. In particular, sup_{A^{-1}S_m}|F|
<1/2 for EVERY m.

The growth argument is the one in density-finite-jets.md: |A(z)|<=r
on |z|<=r for sufficiently large r, and
log M_F(r)<=log B + deg(P) max(0,log M_f(r)), for a fixed B>=1.
Thus F is in X, including the exact order-zero condition. No
monotonicity of phi is required.

For large m, write lambda=|a| and define

    i'_m=(i_m-|b|)/lambda,
    o'_m=(o_m+|b|)/lambda,
    c'_m=c_m/lambda.

The compact set A^{-1}S_m is a certificate (i'_m,o'_m,c'_m).
Indeed, transport an eligible gamma by eta(s)=A(gamma(s/lambda)).
The initial norm of eta is <i_m; eta avoids S_m on the corresponding
tail and is arc-length-parametrized. The old certificate yields
c_m<=L_eta(o_m)<=lambda L_gamma(o'_m), by exact time scaling
and the triangle inequality. These comparisons are valid for
extended lengths. The transported inner and outer radii diverge and

    c'_m/o'_m = c_m/(o_m+|b|) -> infinity.

Consequently F belongs to every U_n with H_n(r)=r.
This construction approximates arbitrary g in J, hence certainly any
g in X, proving that X intersect intersection_n U_n is dense G_delta
relative to X without any completeness assumption on X. This is stronger
than merely knowing each U_n intersect X is dense. Every member has the
uniform path obstruction claimed in B.

## 5. Opposite class and non-vacuity

Nonconstant polynomials in J are dense in X by Taylor approximation
and Hermite correction (density-finite-jets.md). Every such polynomial
belongs to X and has a straight escaping ray of length r. The entire
linear-path class in X is contained in the complement of the dense
G_delta just constructed, hence in a countable union of closed
nowhere dense subsets of X. Therefore it is dense and meagre.

For A and B the infinity-path assertion is not a claim that no infinity
asymptotic paths exist: the classical Iversen theorem gives such a curve
for every nonconstant entire function. A locally rectifiable version
can be obtained by approximating a tail of a continuous escaping
curve on successive compact subintervals by polygonal segments in
open sets on which the modulus exceeds growing thresholds, also
keeping the segments outside growing disks. Concatenation is locally
rectifiable and retains escape of both modulus and spatial position.
The growing Euclidean displacement implies infinite total length.
Neither argument supplies an upper bound on this length.

## 6. Why Baire cannot simply be applied in X

For integers N sufficiently large that phi(r)>0 for r>=N and r>1,
put E_N={f in X : M_f(r)<=exp(phi(r)(log r)^2) for all r>=N}.
The E_N are relatively closed by continuity of M at each fixed r,
and cover X by the little-o condition. Each has empty relative
interior: in any neighborhood of g in X first approximate g by
a polynomial p in J. Fix R larger than the neighborhood disk,
N and all jet-node moduli. Add a Q(z)z^k term exactly as in the
large-circle construction of Section 3, but force the value on the
R-circle above exp(phi(R)(log R)^2). The result is a nonconstant
polynomial in X and in the given neighborhood, outside E_N.
Thus X is meagre in itself. The explicit dense intersection in B
is essential. For arbitrary h_j the relative open sets U_n are still
individually dense by the same polynomial construction, but their
intersection may not be dense or even nonempty. We do not infer an
arbitrary-profile order-zero theorem from them.

## 7. Remaining frontier and verification

* A quantitative relation between available growth budget and the
  attainable number of gates at each radius is still missing.
  Section 3 uses qualitative Runge approximation; it supplies no
  polynomial degree or coefficient bound. Do not confuse A with a
  finite-order result.
* B preserves the uniform barrier level (1/2) under exact local
  approximation; the earlier density note did not impose that
  normalization. No new analytic infinite-product estimate is claimed.
* Formalization order: compact certificates and affine transport in the
  exact ENNReal path model; openness of certificate sets; Baire theorem
  on closed jet fibers; Hermite quotient plus Runge; transfer of the
  explicit imported compact walls. No modifications to the submission
  statements, comparator, or imported proof in this note.
* Literature priority is unresolved. The limited search found the
  original classical construction and growth/path estimates, not a
  definitive novelty determination for A or B.

Sources:
- A. A. Gol'dberg and A. Eremenko, On asymptotic curves of entire
  functions of finite order, Math. USSR-Sb. 37 (1980), 509–533,
  https://doi.org/10.1070/SM1980v037n04ABEH001989 (Russian original 1979).
- https://www.erdosproblems.com/1115
- Hayman and Lingham, Research Problems in Function Theory,
  https://arxiv.org/abs/1809.07200, Problems 2.7 and 2.41.
- [Previous density note](density-finite-jets.md).
- [Imported proof and barrier declarations](../Erdos1115/Imported/GoldbergEremenko.lean);
  attribution in [NOTICE.md](../NOTICE.md).
- [Exact path conventions](../Erdos1115/Statement.lean).
