"""Independent short-pencil rank tests. All arithmetic is modulo 181."""
from orders import activity_polynomial
from check_values import order, p

def words(m):
    return [x for x in range(1 << m) if not x & (x << 1)]

def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) % p for col in cols] for row in a]

def eliminate(basis, rows):
    for row in rows:
        for i, b in basis.items():
            if row[i]:
                row = [(x-row[i]*y) % p for x,y in zip(row,b)]
        if any(row):
            i = next(i for i,x in enumerate(row) if x)
            inv = pow(row[i],-1,p)
            basis[i] = [x*inv % p for x in row]

def ranks(m, z):
    # The first bit of the path is the least significant bit.
    a = words(m)
    b = words(m+2)
    d = len(a)
    L = [[int(not x&1 and not (y & ~(x>>2))) * pow(-z,x.bit_count(),p)
          for y in a] for x in b]
    B = [[int(not (x & (1<<m)) and not ((x & ((1<<m)-1)) & ~y))
          for y in a] for x in b]
    # The rows with final two bits 00 are first. B there is upper incidence.
    Binv = [[int(not x & ~y)*(-1)**((x^y).bit_count()) for y in a] for x in a]
    assert multiply(Binv,B[:d]) == [[int(x==y) for y in a] for x in a]
    K = multiply(Binv,L[:d])
    R = [[(u-v) % p for u,v in zip(left,right)]
         for left,right in zip(L,multiply(B,K))]
    basis = {}
    out = []
    for _ in range(d):
        eliminate(basis,R)
        if out and len(basis) == out[-1]:
            break
        out.append(len(basis))
        if len(basis) == d:
            break
        R = multiply(R,K)
    return out, d

if __name__ == '__main__':
    count = 0
    for z in [12,79,44,31,16]:
        n = order(z)
        assert sum(c*z**i for i,c in enumerate(activity_polynomial(n))) % p == 0
        for m in range(4,10):
            out, d = ranks(m,z)
            print(f'order {n:2d}  z={z:2d}  m={m}  rank {out} of {d}')
            assert out[-1] == d
            count += 1
    print(count, 'short pencils excluded.')
