#!/usr/bin/env python3
"""Exact finite reproduction for the shift-two unrestricted first-nullity theorem."""
from itertools import product
from math import gcd

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

def cross(x, y):
    return (x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2], x[0]*y[1]-x[1]*y[0])

def info(a):
    """Return rank, maximal-minor gcd, squared kernel height, and primitive direction.
    At rank 2 the direction spans the kernel; at rank 1 it spans its orthogonal line."""
    w = [cross(a[0],a[1]), cross(a[0],a[2]), cross(a[1],a[2])]
    det = dot(a[0], w[-1])
    if det:
        return 3, abs(det), 1, ()
    g = gcd(*(x for v in w for x in v))
    if g:
        v = next(v for v in w if any(v))
        t = gcd(*v)
        u = tuple(x//t for x in v)
        return 2, g, dot(u,u), u
    g = gcd(*(x for v in a for x in v))
    if g:
        v = next(v for v in a if any(v))
        t = gcd(*v)
        u = tuple(x//t for x in v)
        return 1, g, dot(u,u), u
    return 0, 1, 1, ()

def main():
    total = outside = shortcuts = equal = gains = 0
    for z in product((-2,-1,0,1), repeat=9):
        a = [z[0:3], z[3:6], z[6:9]]
        c = [[a[i][j]+2*(i==j) for j in range(3)] for i in range(3)]
        r,t,h2,u = info(c)
        ra = info(a)[0]
        energy = dot(z,z) - 4*(3-r)
        bound = 2**(3-ra) * 3**energy
        diagonal = all(v in (-2,0,1) if k%4==0 else v==0 for k,v in enumerate(z))
        assert t<=bound and (t==bound)==diagonal, (a,t,bound)
        if r==2:
            # h2 times projection of each row onto the perpendicular complement.
            projected = [[h2*row[j]-dot(row,u)*u[j] for j in range(3)] for row in a]
            p = info(projected)[0]
        elif r==1:
            p = int(any(dot(row,u) for row in a))
        elif r==3:
            p = ra
        else:
            p = 0
        a2 = [[dot(row,col) for col in zip(*a)] for row in a]
        total += 1
        outside += h2>1
        shortcuts += energy<p
        equal += t==bound
        gains += info(a2)[0]<ra
    result = (total,outside,shortcuts,equal,gains)
    assert result==(262144,29025,24,27,8022), result
    print("total, noncoordinate, energy<projected_rank, equality, strict exponent gains:", result)
if __name__=="__main__":
    main()

