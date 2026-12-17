"""Exact enumeration for the order restriction in PC-90214. No dependencies."""
from fractions import Fraction
from functools import cache
from math import comb, gcd

def sub(a, b, d=0):
    c = a.copy()
    for i, x in enumerate(b):
        c[i+d] -= x
    while c and not c[-1]:
        c.pop()
    return c

@cache
def cyclotomic(n):
    f = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d:
            continue
        g = cyclotomic(d)
        q = [0]*(len(f)-len(g)+1)
        assert g[-1] == 1
        while len(f) >= len(g):
            i = len(f)-len(g)
            q[i] = f[-1]
            f = sub(f, [q[i]*v for v in g], i)
        assert not f
        f = q
    return f

def activity_polynomial(n):
    """Recover monic f from Phi_n(t) = (-t)^d f(-2-t-1/t)."""
    g = cyclotomic(n)
    d = (len(g)-1)//2
    assert len(g) == 2*d+1 and d >= 1
    assert sum(gcd(i,n)==1 for i in range(1,n)) == 2*d
    f = [0]*(d+1)
    for k in range(d,-1,-1):
        a = g[d+k] if d+k < len(g) else 0
        f[k] = (-1)**(d+k)*a
        g = sub(g, [a*comb(2*k,i) for i in range(2*k+1)], d-k)
    assert not g and f[-1] == 1
    return f

def main():
    allowed = []
    total = 0
    assert Fraction(22,7)**2 < 10
    for n in range(3,40):
        mul = 1 if n%2 else 2 if n%4==0 else 4
        if n >= 10*mul:
            continue
        assert gcd((n-mul)//2,n)==1
        f = activity_polynomial(n)
        if n==3:
            assert f == [1,1]
            continue
        if abs(f[0]) != 1:
            print(f'Order {n:2d} excluded by constant coefficient {f[0]}')
            continue
        allowed.append(n)
        total += len(f)-1
        print(f'Order {n:2d} survives. Coefficients in descending order {f[::-1]}')
    assert allowed == [5,7,9,12,30] and total == 14
    print(f'{len(allowed)} orbits, {total} algebraic activities')
if __name__ == '__main__':
    main()
