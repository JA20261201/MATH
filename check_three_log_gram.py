"""Independent rational verification of the three-log Gram *scalar* margins.

No Node, floating point, frozen output, or reuse of the JS atanh routine.
For 1 <= x <= 2 integrate 1/t by composite Simpson with N even panels.
Its absolute error is at most (x-1) h**4 max|f''''|/180; max|f''''| <= 24.
A power-of-two reduction gives ln(x) for every positive rational x.
This does not certify the matrix reduction or the other Yeo certificates.
"""
from fractions import Fraction as Q
from functools import lru_cache


def require(check, message):
    if not check:
        raise ValueError(message)


@lru_cache(None)
def mantissa_log(x):
    require(1 <= x <= 2, "log mantissa outside [1,2]")
    n = 128
    h = (x - 1) / n
    integral = h / 3 * sum(
        Q(1 if i in (0, n) else 4 if i % 2 else 2, 1) / (1 + i * h)
        for i in range(n + 1))
    error = (x - 1) * h**4 * Q(24, 180)
    return integral - error, integral + error


def log_interval(x):
    require(isinstance(x, Q) and x > 0, "log input must be positive rational")
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    lo, hi = mantissa_log(x)
    a, b = mantissa_log(Q(2))
    return lo + min(k*a, k*b), hi + max(k*a, k*b)


def derivative(x):
    return 1 - Q(512, 1000)/x - Q(36, 1000)/(x-1) - Q(170, 1000)/(2*x-1)


def lower_g(x):
    weights = ((Q(512, 1000), x), (Q(36, 1000), abs(x-1)),
               (Q(85, 1000), abs(2*x-1)))
    return x - 1 - sum(weight*log_interval(arg)[1] for weight, arg in weights)


def check():
    for mid, claimed in [(330, 3749046), (711, 3654372), (1093, 118474415)]:
        m, delta = Q(mid, 1000), Q(1, 1000)
        require(derivative(m-delta) < 0 < derivative(m+delta), f"derivative bracket {m}")
        tangent = lower_g(m) - delta * abs(derivative(m))
        require(tangent >= Q(claimed, 10**9), f"published tangent lower bound at {m}")
        print(f"middle {mid}/1000: certified tangent >= {claimed}/1000000000")
    require(log_interval(Q(2))[1] < Q(693148, 10**6), "ln(2) bound")
    require(15-Q(2617, 1000)*log_interval(Q(2))[1] > Q(13186, 1000), "Gram coefficient")


if __name__ == "__main__":
    check()
