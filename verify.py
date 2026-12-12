"""Exact finite regressions for the center-out footrule calculation. No floating point."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, groupby, product
from math import factorial, prod


def foot(r,s):
    return sum(abs(a-b) for a,b in zip(r,s))


def V_orders(n):
    rad = lambda i: abs(2*i-(n-1))
    rings = [list(g) for _,g in groupby(sorted(range(n),key=rad),key=rad)]
    return [sum(xs,()) for xs in product(*(permutations(g) for g in rings))]


def T(i,j):
    return 2*i+1 if i==j else max(i,j) if abs(i-j)==1 else 0


def test_population(n,q):
    idx = range(n)
    heights = range(n+1)
    ps = list(permutations(idx))
    ctr = tuple(idx)
    layer = [{(h,j): 0 for h in heights for j in heights} for _ in idx]
    losses = [[0]*n for _ in idx]
    dmax = n*(n-1)
    p,u = q.numerator,q.denominator
    scale = u**dmax
    for r in ps:
        d = foot(r,ctr)
        wt = p**d*u**(dmax-d)
        H = [sum(r[a] >= t for a in range(t)) for t in heights]
        assert d == 2*sum(H)
        for i in idx:
            layer[i][H[i],H[i+1]] += wt
            for j in idx:
                losses[i][j] += wt*abs(r[i]-j)
    A = [[Q(int(h==0)) for h in heights]]
    for _ in idx:
        A.append([q**(2*j)*sum(A[-1][h]*T(h,j) for h in heights) for j in heights])
    for i in idx:
        for h,j in layer[i]:
            assert Q(layer[i][h,j],scale)==A[i][h]*T(h,j)*A[n-1-i][j]
        if 2*i <= n-1:
            assert sum((j-h)*w for (h,j),w in layer[i].items()) >= 0
    for l in heights:
        for m in range(l,n+1):
            for h in heights:
                for j in range(h,n+1):
                    assert A[l][h]*A[m][j] >= A[l][j]*A[m][h]
    assert A[n][0] > 0
    rad = lambda i: abs(2*i-(n-1))
    for i in idx:
        for j in idx:
            if i!=j and rad(i)<=rad(j):
                assert losses[i][i] < losses[i][j]
    for s in ps:
        if s!=ctr:
            assert sum(losses[i][s[i]]-losses[i][i] for i in idx) > 0
    orders = V_orders(n)
    assert len(orders)==2**(n//2)
    for o in orders:
        for k,i in enumerate(o):
            assert all(losses[i][i] < losses[i][j] for j in o[k+1:])


def finite_check(n):
    # Exact finite empirical instance: repeats proportional to 2^{-d}, n<=4.
    ps = list(permutations(range(n)))
    identity = ps[0]
    maxd = max(foot(r,identity) for r in ps)
    counts = Counter({r:2**(maxd-foot(r,identity)) for r in ps})
    N = sum(counts.values())
    D = [[sum(c*abs(r[i]-j) for r,c in counts.items()) for j in identity] for i in identity]
    L = {s:sum(D[i][s[i]] for i in identity) for s in ps}
    W = {s:Q(1,2**L[s]) for s in ps}
    Z = sum(W.values())
    odds = max(W[s]/W[identity] for s in ps if s!=identity)
    assert Z/W[identity]-1 <= (factorial(n)-1)*odds
    V = set(V_orders(n))
    for o in ps:
        masses = {}
        for s in ps:
            q,normalizer = Q(1),Q(1)
            for k,i in enumerate(o):
                denom = sum(Q(1,2**D[i][s[j]]) for j in o[k:])
                normalizer *= denom
                q *= Q(1,2**D[i][s[i]])/denom
            assert q/(W[s]/Z) == Z/normalizer
            masses[s]=q
        assert sum(masses.values())==1
        if o in V:
            gap = min(D[i][j]-D[i][i] for k,i in enumerate(o) for j in o[k+1:])
            assert gap>0 and 1-masses[identity] <= Q(n*(n-1), 2**gap)
            assert sum(masses[s]*(L[s]-L[identity]) for s in ps) <= N*n*(n-1)*(1-masses[identity])
    print(f'n={n} empirical N={N}, {len(ps)} orders × {len(ps)} states: exact proposal, posterior and KL ratio identity OK')


if __name__=='__main__':
    for n in range(1,8):
        for q in (Q(1,2),Q(2,3),Q(9,10)):
            test_population(n,q)
        print(f'n={n}, {factorial(n)} permutations, {len(V_orders(n))} V orders, three exact weights: OK')
    for n in range(2,5):
        finite_check(n)
