# A weighted total-length lift for entire functions

**Written estimate, no novelty or Lean claim.** For every nonconstant entire f and every ε>0, there is a single asymptotic path to infinity along which |f|→∞ and whose total Euclidean length inside the disk |z|<r, counting every visit, satisfies

    L(r) = o(r sqrt(log r · log M_f(r)) (log log r)^(1/2+ε)).

In particular for finite order ρ it has L(r)=o(r^(1+ρ/2+δ)) simultaneously for all δ>0, and in order zero L=o(r^(1+δ)). The latter exponent conclusion for total length is already in [Toppila (1984), Theorem 4](https://www.acadsci.fi/mathematica/Vol09/vol09pp079-087.pdf), which credits a connection with Chang's work; no claim is made that the displayed explicit M_f estimate is absent from prior work. The estimate does not identify a sharp length rate in terms of M_f. Literal total length o(r) cannot hold for a path to infinity: the first crossing already costs at least r−|z(0)|.

Start with a local inverse at one nonzero regular value, and choose a small open angular arc on the target circle of radius R₀ inside its disk of definition. For each θ in that arc, lift the increasing radial segment w=t e^(iθ) maximally from t=R₀. Discard the countable set of angles of nonzero critical values for endpoint considerations. The union of the open initial segments R₀<t<T_θ gives an open subset on which the corresponding inverse F is holomorphic and injective: at every finite part of a lifted segment a finite chain of regular local inverses persists under small perturbations of the ray; uniqueness from the common initial inverse chart makes these continuations agree. A lift encountering a critical point terminates there, so the domain uses only segments on which regular continuation succeeds. Injectivity follows immediately from f(F(w))=w. If a ray avoiding critical values terminates at a finite T_θ>R₀, its lift must tend to infinity. Otherwise there is a bounded subsequence converging to a preimage of T_θ e^(iθ); this preimage is regular, and its inverse chart extends the terminal part of the segment, a contradiction.

Take the complete radial length density

    λ(r) = 1 / [(e+r) sqrt(log(e+r)) · (log log(e^e+r))^(1/2+ε)].

It decreases to zero, has finite planar square integral, and every curve escaping to infinity has infinite λ-length (integrate the primitive of λ along successive radius crossings, using |d|z|/dt|≤|z'| almost everywhere). Injective change of variables gives a finite integral of λ(|F|)²|F'|² on the inverse domain. Fubini in polar coordinates gives finite E_θ=∫ λ(|F|)²|F'|² t dt for almost every θ. If its target endpoint is finite, Cauchy–Schwarz with dt/t bounds the λ-length of the segment by √(E_θ log(T_θ/R₀)), contradicting completeness. Hence almost every ray in the chart lifts indefinitely. The lift is itself proper since |f(F(te^(iθ)))|=t→∞.

Fix one such ray. At radius r, every visit to the disk occurs for t≤M_f(r). For any fixed A>R₀ the length from the compact initial segment up to A is a finite number L_A. On later visits, λ(|F|)≥λ(r). Cauchy–Schwarz on the set of visit times, with dt/t measure at most log⁺(M_f(r)/A), gives

    L(r) ≤ L_A + sqrt(log⁺(M_f(r)/A)) sqrt(E_θ(A,∞)) / λ(r).

Here E_θ(A,∞) is the weighted energy over all t>A and tends to zero. Divide by sqrt(log M_f(r))/λ(r), let r→∞ and then A→∞. This gives the claimed little-o bound without picking a separate path for each radius. Liouville ensures M_f(r)→∞, so the finite initial length vanishes in that normalization. The finite-order corollary follows from log M_f(r)=O(r^(ρ+δ)) for every δ>0. No first-exit length is substituted for total length.

## Exact angular second moment and formalization order

For a fixed disk radius r (the chosen angle may depend on r), unweighted Cauchy–Schwarz with dt/t on the visit set and injective area change give ∫_arc L_θ(r)^2 dθ≤πr² log⁺(M_f(r)/R₀). The weighted argument above chooses one angle for all r. In the Lean slice, use u=log(t/R₀): z_θ'(u)=tF'(te^(iθ)), and both the squared energy and the visit-set Cauchy–Schwarz become ordinary u integrals. Prove those deterministic inequalities before inverse continuation.

For the cardinal note, a small independent first step is the counting-gauge comparison and its converse: if an increasing integer gauge g has stepComparison(g,r)≥k≥2 then g(k)≤r. [#514's pinned threshold module](https://github.com/Svyable/erdos-514/blob/83858f98b95fc4688c953948d667c077dfe8ebca3256cc2009e0d7ddf8391e41/Erdos514/DominatingThreshold.lean) supplies the existing step comparison definitions and one direction. Smooth witnesses and the analytic import are separate. Landing this note does not change the original #1115 Lean target or claim a new solution.

For a concrete convention check, even a proper path with linear first-hit length can have much longer total visits. On the positive real axis ascend except at R_n=2^(2^n): descend to n+1, oscillate between n+1 and n+2 for total distance R_n, then return to R_n and continue. This is a proper path for f(z)=z. First-hit length remains O(r) because completed detours have total length O(R_n) when R_n≤r, but total length inside radius n+3 is at least R_n. This is an example of paths differing, not an obstruction for f(z)=z itself.
