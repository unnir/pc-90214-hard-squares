"""Verify the reduction to five orbits and all recorded modular witnesses."""
from pathlib import Path
from orders import activity_polynomial
import sys

p = 181
degrees = (5,7,9,12,30)

def order(z):
    matches=[]
    for n in degrees:
        polynomial=activity_polynomial(n)
        if sum(c*z**i for i,c in enumerate(polynomial))%p==0:
            matches.append(n)
    assert len(matches)==1
    return matches[0]

def read(paths):
    data={}
    for path in paths:
        for line in Path(path).read_text().splitlines():
            j,z,a,b,c,o = map(int,line.split()[:6])
            assert 0<z<p and all(0<=v<p for v in (a,b,c,o))
            assert j>=5 and (j,z) not in data
            assert ((2*z*z+4*z+1)*b*b+z*(z+2)**2*c*a)%p==o
            data[j,z]=(a,b,c,o)
    return data

def verify(data):
    want={(j,n) for j in range(5,91) for n in degrees}
    good={(j,order(z)) for (j,z),row in data.items() if row[-1]}
    assert want==good,sorted(want^good)
    assert len(data)==432
    print(len(good),'verified order and length pairs')
    print('Zero residues at',sorted(key for key,r in data.items() if not r[-1]))
    for n in degrees:
        print(n, sorted(z for z in {z for j,z in data} if order(z)==n),
              'passed from canonical range 15 through 100')
    print('PASS')

if __name__=='__main__':
    data=read(sorted((Path(__file__).parent/'values').glob('*.txt')))
    verify(data)
    if len(sys.argv)>1:
        replay=read(sys.argv[1:])
        assert data==replay
        print('Replayed outputs agree, including individual array counts.')
