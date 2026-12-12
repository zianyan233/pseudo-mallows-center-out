# Center-out factorization for Spearman-footrule Pseudo-Mallows

**Question.** Liu, Vitelli, Mannino, Frigessi & Scheel (ICML 2026), [§2.2, Definition 2.1, equations (2)–(8), and Optimal Pseudo-Mallows Conjecture](https://proceedings.mlr.press/v306/liu26ee.html); [earlier formulation, §2.4](https://arxiv.org/abs/2205.13911v1). We consider a fixed order in the sense of (7), a uniform prior, full iid rankings of a fixed number n≥1 of items, and a fixed α>0. Independence is the model assumption in §2, not an inference from the displayed marginal distribution alone. The priority permutation v and the visit order o are inverses. The chosen order may be any one of the V-orders but is not averaged over a mixing distribution. This is the joint KL in (7), not the sum of marginal KLs in (19). Logarithms are natural. By relabeling items according to their true ranks take the center to be the identity, with ranks 1,…,n. Write β=α/n, d(r,s)=Σ_i|r_i−s_i|. Each observation R has probability proportional to exp(−βd(R,id)). A V-order visits i by nondecreasing |2i−(n+1)|, breaking ties arbitrarily. For a candidate consensus s and order o, put X_{ij}=β Σ_{t=1}^N |R^{(t)}_i−j|, L_N(s)=Σ_i X_{i,s_i}. The posterior mass P_N(s) is exp(−L_N(s))/Z_N with Z_N=Σ_s exp(−L_N(s)). The proposal mass is

     q_{o,N}(s) = ∏_{k=1}^n [exp(−X_{o_k,s_{o_k}}) / D_k(s)],
     D_k(s) = Σ_{j=k}^n exp(−X_{o_k,s_{o_j}}).

Although written on a full path, the set {s_{o_j}:j≥k} is exactly the complement of the ranks fixed at times <k. Thus D_k is determined by that prefix; the next factor is a normalized conditional probability. The product is normalized by iterated summation. In the formal proof, summing the product of the first t factors over all complete permutations gives (n−t)! by averaging over swaps with the first unvisited position. These expressions are unchanged by a simultaneous relabeling of the item coordinates of all observations, candidate permutations and the order.

**Claim.** Simultaneously for every V-order o, almost surely
KL(q_{o,N}‖P_N)=O((1+N)exp(−cN)) with a deterministic c>0. In particular the actual ELBO regret tends to 0. If 0<α n²<1, every other order almost surely has both quantities tending to +∞. No assertion of exact finite-N optimality is made.

### 1. An exact cut-height identity

The area statistic and Motzkin step multiplicities below are classical: see Guay-Paquet & Petersen, [*The generating function for total displacement*](https://arxiv.org/abs/1404.4674), Propositions 3.2 and 4.2. We supply a counting proof to track the weight at a marked cut; the point is the ordered comparison of opposite steps under an exponential tilt, not the path enumeration by itself.

Set H_t(r)=#{a≤t:r_a>t}, 0≤t≤n. H_0=H_n=0. Summing the lengths of the right-going edges gives d(r,id)=2Σ_t H_t(r), since the signed displacements sum to zero. Write z=exp(−2β). Define a symmetric tridiagonal array T, indexed by 0,…,n, by T(h,h)=2h+1, T(h,h+1)=T(h+1,h)=h+1, and zero otherwise. Put a_0(h)=1[h=0], a_{m+1}(j)=z^j Σ_h a_m(h) T(h,j). For each 1≤i≤n the total **unnormalized** weight of paths crossing heights h,j at times i−1,i is

     Σ_{r:H_{i−1}=h,H_i=j} exp(−βd(r,id)) = a_{i−1}(h) T(h,j) a_{n−i}(j).   (A)

Here is a counting proof, without a probabilistic independence assumption. Expose cuts through t, with F=n−t unseen indices and h=H_t. Among unseen rows, exactly h point to seen columns; among unseen columns, h originate in seen rows. Interchanging row t+1 with a uniformly selected unseen row and independently column t+1 with a uniformly selected unseen column preserves the counting measure, all earlier heights and any function of them. Among the F² choices, h² give a down step (both selected positions incident to the seen part); (F−h)(F−h−1) give an up step (both internal to the unseen square but not matched to each other); and (F−h)(2h+1) give a flat step. Hence the conditional counts given any realizable height prefix have the indicated fractions. Put C(F,h)=F! binom(F,h) (zero for h>F). Elementary cancellation shows each transition fraction equals T(h,j) C(F−1,j)/C(F,h). Starting with n!=C(n,0) permutations, these factors telescope to 1 at the terminal cut. Consequently the count of permutations with any prescribed height path from 0 to 0 is the product of its T-weights (a path with a forbidden transition contributes zero, and a path ending at zero cannot exceed its number of remaining steps). Multiply by z raised to the path area. Reverse the suffix, using symmetry of T, and sum on the two sides of the edge i. This gives (A); each interior height, including h and j when interior, is charged exactly once.

Every two-row, two-column ordered minor of T is nonnegative: a nonzero off-diagonal product in such a minor forces consecutive equal row and column index sets {h,h+1}; then the determinant is (2h+1)(2h+3)−(h+1)²>0. The same holds for K(h,j)=T(h,j)z^j. For L≤M, u<v,

     a_L(u)a_M(v) ≥ a_L(v)a_M(u).                                          (B)

Indeed this holds at L=0. For L>0 expand both products and pair summands with exchanged source indices. Each pair is the previous determinant times an ordered minor of K, so induction proves (B).

For i≤n+1−i, take L=i−1, M=n−i. By (A), (B) and symmetry, the total weight of every up step from h to h+1 at i is at least that of its reverse. Hence E(H_i−H_{i−1})≥0. This difference equals 1[R_i>i]−1[(R⁻¹)_i<i]. Inversion preserves footrule weight. As Pr(R_i=i)>0, we get **Pr(R_i<i)<1/2** in the left half, including the center. The reflected right-half statement is Pr(R_i>i)<1/2.

### 2. Every outward alternative is strictly worse

Let L_i(a)=E|R_i−a|. For i<j and a<b the matrix L satisfies

     L_i(b)−L_i(a) ≥ L_j(b)−L_j(a).                                        (C)

Indeed g(r)=|r−b|−|r−a| is nonincreasing. Pair every permutation with its swap at rows i,j. The permutation assigning the smaller rank to row i has at least the other's weight by the elementary Monge inequality for absolute value. Thus each pair contributes nonnegatively to E[g(R_i)−g(R_j)]. For a=i,b=j the identity pair contributes strictly positively. Denote reflection by i'=n+1−i. Simultaneously reflecting positions and ranks preserves the law, so L_{i'}(j')=L_i(j).

For i≤i', a<i implies L_i(a)−L_i(i)≥(i−a)(1−2Pr(R_i<i))>0. For i<i', strict (C) with j=i', a=i and b=i', together with reflection, gives L_i(i')>L_i(i). For b>i', (C) gives L_i(b)−L_i(i')≥L_{i'}(b)−L_{i'}(i')>0 by reflection of the first inequality (for i=i' use equality in place of (C)). Reflecting proves the other half. Thus **L_i(b)>L_i(i) whenever b≠i and |2b−(n+1)|≥|2i−(n+1)|**. Only alternatives satisfying this inequality can still be available on a correct V-order prefix. A tied alternative can already have been used, depending on the tie choice. No conditioning of the empirical loss on ranks excluded by that prefix is used.

### 3. From strict margins to the actual joint KL

For any permutation s≠id, E[d(R,s)−d(R,id)]>0. Indeed exp(−βd(r,s)) has the same sum over r as exp(−βd(r,id)) by reindexing positions. Apply exp(x)≥1+x to x=−β(d(r,s)−d(r,id)), strict at r=id, multiply by exp(−βd(r,id)) and sum. For n≥2 take δ>0 to be half the minimum of the finitely many positive gaps here and in §2. For each permutation r the indicators 1[R^{(t)}=r] are iid bounded with mean P(R=r). The scalar strong law gives convergence of their frequencies on an event of probability one; intersect these events for the finitely many r. Every empirical loss per observation is a linear combination of those frequencies. Hence on this same event all the corresponding empirical **mean** gaps exceed δ simultaneously for every sufficiently large N. Work on any such sample path and put c=βδ.

The posterior assigns id probability at least 1/(1+(n!−1)e^{−cN}). At a correct prefix, each remaining competing rank in the proposal has weight relative to the true one at most e^{−cN}. The first-error union bound therefore gives 1−q_{o,N}(id)≤n(n−1)e^{−cN}. Write B=βNn(n−1). Since L_N(s)−L_N(id)≤B and log q_{o,N}(s)≤0, we have

     KL(q_{o,N} ‖ P_N) ≤ log Z_N + L_N(id) + (1−q_{o,N}(id))B.

The first two terms sum to log(1/P_N(id))≤(n!−1)e^{−cN}. Thus

     0 ≤ KL(q_{o,N} ‖ P_N)
       ≤ (n!−1)e^{−cN} + n(n−1)e^{−cN}βNn(n−1).

For n=1 the only distribution is exact. No finite-sample ranking tie assumption is needed.

### 4. Precise meaning of the statement

Let Z_N be the posterior normalizer in (2), and Z^{PM}_{o,N}(s) the product of sequential denominators in (4). The numerators agree, giving exactly

     ELBO_{o,N} = Σ_s q_{o,N}(s) log Z^{PM}_{o,N}(s)
                = log Z_N − KL(q_{o,N}‖P_N).

Read the nested fraction printed in (8) as the product obtained in the preceding derivation and in the earlier formulation. This takes the removable extension when log Z^{PM}_{o,N}(s)=0, including n=1, instead of dividing by zero.

Thus the difference between the best ELBO and **every** V-order ELBO is bounded by the displayed KL, almost surely tending to zero exponentially. In particular V orders all attain the optimal limiting joint KL, zero. If the conjecture's literal uncentered limit is used, for n≥2 it is −∞ for **every** ordering: log Z_N/N→−β E d(R,id)<0 by the same strong law and posterior gaps, and all ELBOs are at most log Z_N. Thus its extended-real argmax does not distinguish orders (and a real-valued limit need not exist). The absolute regret result uses the original finite-N objective; it is not based on declaring tied infinite values optimal. The source places the limit inside the maximization and discusses the finite-sample case separately in §2.3.2. The result does not assert that V-orders are exactly tied at each large finite N, nor that they exhaust all orders with vanishing KL for each possible fixed α. Section 5 proves necessity under an explicit weak-signal condition.

### 5. Weak-signal converse

For each fixed α with 0<α n²<1, almost surely every non-V order has joint KL and absolute ELBO regret tending to +∞. This sufficient range is not claimed sharp. Together with the all-scale positive result it characterizes exactly which orders work for every positive scale.

A non-V order visits some i before j with |2j−n−1|<|2i−n−1|. Put f(u)=|u−j|−|u−i| and U(a)=Σ_{u=1}^n |u−a|. Then U(j)−U(i)=(j−i)(i+j−n−1)≤−|j−i|, since the product is negative and the second factor is integral. Uniformly summing over permutations gives n Σ_r f(r_i)=n![U(j)−U(i)]. For the tilted weight w(r)=exp(−βd(r,id)), we have 0≤n(1−w(r))≤αd(r,id)≤α n²<1. As |f|≤|i−j|, the difference between the tilted sum n Σ_r w(r)f(r_i) and its uniform counterpart has absolute value strictly smaller than n! |i−j|. The tilted sum remains negative.

Consequently q_{o,N}(id)≤exp(X_{ij}−X_{ii})→0 exponentially: the correct path must choose rank i while rank j remains available. The global posterior margins still hold. Since q log q≥q−1, the joint KL is eventually at least cN(1−q_{o,N}(id))−n!, hence tends to +∞. Comparing to any V-order using the exact ELBO identity proves divergence of the regret as well.

### 6. The probability step in the formal proof

The proof in §3 can invoke the strong law for bounded iid indicators. The checked development proves the required special case directly. On a finite alphabet with probabilities p(a), the definition of iid requires measurable coordinate events and the probability of each length-N word s to equal ∏ᵢ p(sᵢ). This is the full finite-dimensional product law, not a convergence hypothesis.

For any centered function f with |f|≤1 and ε>0, put t=min(1/4, ε/4). Since exp(−x)≥1−x, for x≤1/2 we have exp(x)≤1+x+2x²: multiply by 1−x and use x²(1−2x)≥0. Hence

    E exp(t f) ≤ 1+2t² < exp(t ε),
    b := E exp(t(f−ε)) < 1.

Summing over finite words, the probability of Σᵢ f(Xᵢ)≥Nε is at most bᴺ. Indeed, on this event the product of the N exponential factors is at least 1, and the sum of the products weighted by the word probabilities factors exactly. Borel–Cantelli gives the eventual strict upper inequality almost surely. Apply the same argument to −f and intersect over ε=1/(k+1), k≥0. Using f(x)=1[x=a]−p(a), then intersecting over all letters, proves the simultaneous frequency convergence used in §3. In the application each letter is a full ranking.
