"""Exact examples of the written symmetry obstruction; not its universal proof."""
from itertools import product

CELLS = tuple(product(range(3), repeat=3))
# Physical indices f=0, j=1 (anchor), g=2.
WEIGHTS = (1, 2, 4)


def witness(q):
    u = 2**(q//2)
    n = 2**(q%2)
    Q = n*u*u
    # A = numerator/u^2; QA = n*numerator. Two actual products.
    x0, x1 = (u, 1, 0), (0, 1, u-1)
    y0 = (1, -2*u**3, 0)
    y1 = (0, 2*(u**3+u*u+u+1), 4)
    numerator = {c: x0[c[0]]*x0[c[1]]*y0[c[2]]
                    + x1[c[0]]*x1[c[1]]*y1[c[2]] for c in CELLS}
    T = {c: WEIGHTS[c[0]] if c[0] == c[1] == c[2] else 0 for c in CELLS}
    B = dict.fromkeys(CELLS, 0)
    B[0,0,1] = -(2//n)*u
    B[2,2,1] = (2//n)*(u-1)
    B[0,1,1] = B[1,0,1] = -(2//n)
    B[1,2,1] = B[2,1,1] = 2//n
    residual = {c: numerator[c]-u*u*T[c]-u*u*Q*B[c] for c in CELLS}
    expected = dict.fromkeys(CELLS, 0)
    expected[1,1,1] = 2*(u+1)
    expected[2,2,1] = 2*(1-u)
    expected[1,2,1] = expected[2,1,1] = -2
    expected[0,1,0] = expected[1,0,0] = u
    expected[1,1,0] = 1
    expected[2,2,2] = 4*(1-2*u)
    expected[1,2,2] = expected[2,1,2] = 4*(u-1)
    expected[1,1,2] = 4
    assert residual == expected
    assert max(map(abs,residual.values())) == 8*u-4
    assert max(map(abs,B.values())) == 2*u//n
    assert all(numerator[c] == numerator[(c[1],c[0],c[2])] for c in CELLS)
    assert numerator[0,0,0]*numerator[2,2,2] != 0
    assert numerator[0,0,2] == numerator[2,2,0] == 0
    assert B[0,0,1] != B[1,0,0]
    wrong = {c: numerator[c]-u*u*T[c]+u*u*Q*B[c] for c in CELLS}
    assert max(map(abs,wrong.values())) > 8*u-4
    return max(map(abs,residual.values())), max(map(abs,B.values()))


if __name__ == '__main__':
    for q in (*range(2,21),31,32,63,64,127,128):
        residual,height = witness(q)
        print(f'q={q}: exact residual numerator {residual}, height {height}')
    print('Both parities and incorrect-correction control passed.')
