#!/usr/bin/env python3
"""Independent exact check of the weak-signal separation, n = 1,...,8.
Set q = exp(-α/n) = (n³+1)/(n³+2). Then
αn² = n³ log(1+1/(n³+1)) < n³/(n³+1) < 1.
"""
from itertools import permutations
from math import factorial


def replay(n):
    center = tuple(range(n))
    orders = tuple(permutations(center))
    radius = [abs(2*i+1-n) for i in center]
    u = [sum(abs(i-j) for j in center) for i in center]
    a = n**3+1
    s = (a+1)**(n*n)
    cost = [[0]*n for _ in center]
    for row in orders:
        d = sum(abs(j-x) for j,x in enumerate(row))
        w = a**d * (a+1)**(n*n-d)
        assert 0 <= n*(s-w) < s
        for i,x in enumerate(row):
            for j in center:
                cost[i][j] += w*abs(x-j)
    for i in center:
        for j in center:
            assert u[j]-u[i] == (j-i)*(i+j+1-n)
            if i != j:
                assert (cost[i][j] < cost[i][i]) == (radius[j] < radius[i])
                assert cost[i][j] != cost[i][i]
    good, bad = 0, 0
    for order in orders:
        v = all(radius[i] <= radius[j] for i,j in zip(order,order[1:]))
        inversion = any(cost[i][j] < cost[i][i]
                        for k,i in enumerate(order) for j in order[k+1:])
        assert v != inversion
        good += int(v)
        bad += int(inversion)
    assert good == 2**(n//2) and good+bad == factorial(n)
    print(f"n={n} q={a}/{a+1} V={good} non-V with strict inversion={bad}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required.")
    for n in range(1,9):
        replay(n)
