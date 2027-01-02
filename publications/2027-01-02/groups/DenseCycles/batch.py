"""Exact finite checks of dense selection and greedy accounting.

The stripped copies use the unit-cost r-1 construction. The final small
residual is recorded, not priced. No enumeration of cycle columns here.
"""
from math import isqrt
import sys


def check(ok, label):
    if not ok:
        raise ValueError(label)


def ceildiv(n, d):
    return (n + d - 1) // d


def batch(r, q, U, x, corrupt=False):
    ell = ceildiv(r, x)
    m = ceildiv(3*r + U, 3*ell)
    W = ell*m - r
    check(ell >= 2 and (ell-1)*x < r <= ell*x, "reciprocal ceiling")
    check(U <= 3*W < U + 3*ell and W >= 2, "width ceiling")
    check(3*U <= 10*W and 25*W <= 9*U, "width bounds")

    def jump(t):
        return q*t - ((m-t)//W)*(ell-1) - 1

    lo, hi = U, 5*U
    check(jump(lo) <= 0 < jump(hi), "unbracketed crossing")
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if jump(mid) > 0:
            hi = mid
        else:
            lo = mid
    L = hi - int(corrupt)
    J = jump(L)
    check(jump(L-1) <= 0 < J, "not the first positive J")
    lam = ell + q*W
    a = m - L
    check(U < L <= 5*U and 2*W+4 <= L and a > 2*W+2, "dense lengths")
    check(1 <= J <= q+ell-1 < lam, "jump size")
    d = q*a + (a//W)*(ell-1) + 2 + J
    check(d == q*m+1 < q*r and ell*d == q*r+lam, "turn weights")
    b, h = a-W-1, L+2*W+2
    check(0 < b <= x and b+h == m+W+1, "batch accounting")
    check(0 < r-ell*b <= ell*h and h <= 8*U, "reciprocal error")
    check(r <= 4*q*h*h, "overhead scale")
    check((x-b)*r <= x*x + 8*U*r, "remainder bound")
    return b, m+W+1, h


def run(r, q, g, corrupt=False):
    U = 1 + isqrt((r-1)//q)
    check(q*(U-1)**2 < r <= q*U*U, "scale rounding")
    copies, x = divmod(g, r-1)
    made = rank = copies*(r-1)
    excess = count = k = small = 0
    depth = r.bit_length().bit_length()
    while x > 1000*q*U:
        check(x < r, "residual range")
        b, f, h = batch(r, q, U, x, corrupt)
        y = x-b
        if count < 3:
            check(100*y <= (51, 27, 25)[count]*r, "initial contraction")
        if x*x < 8*U*r:
            small += 1
            check(y <= 16*U <= 1000*q*U, "small step")
        else:
            check(r*y <= 2*x*x, "large step")
            if count >= 3:
                check(4*x <= r, "contraction entry")
                k += 1
                check(k <= depth, "descent depth")
                check((2*y << (1 << k)) <= r, "iterated contraction")
        made += b
        rank += f
        excess += h
        count += 1
        x = y
        check(made+x == g and rank-made == excess <= 8*U*count,
              "telescoping")
    check(count <= 4+depth and small <= 1, "step bound")
    check(0 <= x <= 1000*q*U and made+x == g, "residual accounting")
    check(rank+x <= g+8*U*count, "partial cost plus unpriced residual size")
    return count, small, k


def cases():
    for p in (2, 3, 5, 7, 11):
        for q in (p, p**2, p**4):
            for e in (2, 5, 12, 19, 20, 21, 22, 23, 29, 40, 63, 80):
                r = p**e
                U = 1 + isqrt((r-1)//q)
                stop = 1000*q*U
                edges = {1, r-1, r, stop, isqrt(8*U*r), (r-1)**2}
                for d in (2, 3, 4, 7, 41, max(2, r//stop)):
                    edges.add(r//d)
                for g in sorted({t+i for t in edges for i in (-1, 0, 1)
                                 if t+i > 0}):
                    yield r, q, g
    for e in (256, 512, 1024):
        r = 2**e
        for g in (r-2, isqrt(r*r//2), r**3*(r-1)+r-2):
            yield r, 2, g


def main(args):
    if args == ["--negative-control"]:
        run(2**40, 2, 2**40//3, True)
        raise ValueError("negative control escaped detection")
    check(not args, "unexpected arguments")
    runs = active = steps = small = tail = longest = 0
    for r, q, g in cases():
        n, s, k = run(r, q, g)
        runs += 1
        active += int(n > 0)
        steps += n
        small += s
        tail += k
        longest = max(longest, n)
    check(active and small and tail and longest >= 8, "coverage")
    print(f"PASS runs={runs} active={active} batches={steps} "
          f"large={steps-small} small={small} large_after_three={tail} "
          f"max_batches={longest}")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except ValueError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        sys.exit(1)
