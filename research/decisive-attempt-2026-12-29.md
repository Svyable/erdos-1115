# Decisive-result attempt on Erdős #1115 (29 December 2026)

**Verdict: NO HIT.** No counterexample, no matching closure of an open
statement or open variant, and no theorem strictly stronger than a
conjectured statement was obtained. This note records the frozen
statements, the literature that was actually read, and the remaining gap.
It is not a proof and not a Palomar claim.

## Frozen statements

The printed problem, as restated on https://www.erdosproblems.com/1115
(accessed 29 December 2026; page last edited 29 December 2025), asks:
if \(f\) is entire of finite order and \(\Gamma\) is a rectifiable path on
which \(f(z)\to\infty\), estimate the length \(\ell(r)\) of \(\Gamma\) in
\(|z|<r\) in terms of \(M(r)=\max_{|z|=r}|f(z)|\), and in particular
whether a path with \(\ell(r)\ll r\) always exists.

The repository formalizes the negative answer to the linear-length
question as `Erdos1115.MainStatement`, and the order-zero
Gol'dberg–Eremenko threshold as `Erdos1115.SlowGrowthStatement`.
Those two declarations are already proved on `main` from the imported
construction. They are not reopened here.

Accepted background used only as literature, not as new theorems:

- Hayman: if \(\log M(r)=O((\log r)^2)\), almost every ray is an
  asymptotic path of length \(r\).
- Gol'dberg–Eremenko, Theorem 1, and independently Toppila (1980):
  for every \(\phi(r)\to\infty\) there is an entire \(f\) with
  \(\log M(r)=O(\phi(r)(\log r)^2)\) and no asymptotic path of linear
  length. The same obstruction exists at every prescribed finite order.
- Toppila (1984), Theorem 4: every entire function of order zero has an
  asymptotic path with total length \(o(r^{1+\delta})\) for every
  \(\delta>0\).
- Zhang Guanghou, *The length of an asymptotic path of an entire
  function*, Sci. Sinica 22 (1979), 991–999. The English scan was read
  from the publisher PDF. Theorem 2: every transcendental entire
  function of finite order \(\rho\) has a rectifiable path to infinity
  on which \(\log|f(z)|/\log|z|\to+\infty\) and
  \[
  \limsup_{r\to\infty}\frac{\mathrm{mes}\,L_r}{r^{1+\rho/2+\varepsilon}}=0
  \]
  for every \(\varepsilon>0\), where \(L_r\) is the part of the path in
  \(|z|\le r\). Theorem 1 gives, for a finite asymptotic value, the
  bound \(\mathrm{mes}\,L_r\le O(r\sqrt{U(r)})\) with
  \(U(r)=r^{\rho(r)}\) a precise order. The paper states that Erdős
  asked for an estimate in terms of \(M(r)\), and that the estimate
  obtained is slightly weaker, using the type function \(U(r)\).
  No matching lower bound and no estimate in terms of \(M(r)\) appear
  in the nine pages.

The repository note `research/WeightedTotalLength.md` records a written
total-length bound
\[
L(r)=o\bigl(r\sqrt{\log r\cdot\log M_f(r)}\,(\log\log r)^{1/2+\varepsilon}\bigr)
\]
and states that this does not identify a sharp rate in terms of \(M_f\).
That note is not a closed theorem of this attempt.

## Open gap closest to a decisive result

The linear-length question is already answered negatively. The remaining
request in the printed problem is an optimal length estimate in terms of
\(M(r)\). A decisive closure of that request would need matching upper
and lower bounds: a path whose total in-disc length is controlled by an
explicit function of \(r\) and \(M(r)\), together with finite-order
examples for which every asymptotic path is at least that large, up to
constants, on a sequence of radii.

No such matching pair was proved here.

## What was checked

Repository state on 29 December 2026: `main` at `1781eb6`. All eight
pull requests are closed; none is open. There are no issues separate
from those pull requests. Conversation and review comments on the
recent pull requests are empty, except the owner close comment on
superseded PR #2. No other cloud agent is running on this repository.

An external note posted on 28 December 2026 claims, without human
review, an upper bound \(O(r\sqrt{\log\log M(2r)})\) and matching
examples. That claim was not imported, not formalized, and not accepted
as a theorem. Two elementary geometric points behind any spiral lower
bound were checked only numerically, on a grid, and are not proofs:

- With a wall thick enough to close sampling gaps, a grid path from
  \(|z|=2\) to \(|z|=3\) that avoids an \(N\)-turn spiral of the form
  \(r=2+\tau/N\), \(\theta=2\pi\tau\), had length larger than
  \(4\pi(N-1)\) for \(N=2,\ldots,7\).
- With the corridor kept open, a five-point Laplace solve of harmonic
  measure gave rapidly decreasing values at the origin for
  \(N=1,\ldots,4\). The computation underflowed at \(N=5\) and does
  not determine the decay exponent.

These checks neither prove nor refute a sharp length law.

Zhang's 1979 paper was obtained from the publisher and read. It supplies
the total-length exponent \(1+\rho/2+\varepsilon\), which is already the
bound quoted from the 1977 paper in Hayman–Lingham, Update 2.7. It does
not close the estimate in terms of \(M(r)\).

## What remains open

- An optimal estimate of total in-disc length in terms of \(M(r)\) for
  finite-order entire functions.
- Matching upper and lower bounds for that estimate, including the
  order-zero range above Hayman's \((\log r)^2\) threshold.
- Any Lean formalization of a new length theorem. Existing Challenge
  and Comparator statements were left unchanged. No new Challenge file
  was added.

Erdős #1115 is not claimed to be solved beyond the classical negative
answer to the linear-length question.
