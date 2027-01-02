"""Construct simultaneous 0/1 packet witnesses and replay their ranks.

Python 3.8+, standard library only. A profile is a sequence of positive
finite string lengths. Matrix rows are bit masks, bit j for column j.
The witness uses decreasing finite lengths, persistent coordinates last.
Run with --negative-control to omit the second window of a forced split;
a rank mismatch must then terminate the program with status 1.
"""
import argparse
import sys
from bisect import bisect_right
from itertools import accumulate, combinations_with_replacement


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rank(rows, p=2):
    """Gaussian elimination of binary rows over the prime field F_p."""
    basis = {}
    if p == 2:
        for x in rows:
            while x:
                i = x.bit_length()
                if i not in basis:
                    basis[i] = x
                    break
                x ^= basis[i]
    else:
        for x in rows:
            v = [(x >> j) & 1 for j in range(x.bit_length())]
            while v:
                if not v[-1]:
                    v.pop()
                elif len(v) not in basis:
                    scale = pow(v[-1], -1, p)
                    basis[len(v)] = [a * scale % p for a in v]
                    break
                else:
                    v = [(a - v[-1]*b) % p for a, b in zip(v, basis[len(v)])]
    return len(basis)


def cuts(cols, rows, shift):
    limit = max((*cols, *rows, 1))
    return {t: sum(x-shift for x in cols if x >= t)
            + sum(x-shift for x in rows if x < t)
            for t in range(1, limit+2)}


def side(cols, rows, long_side, corrupt):
    """Return windows as bit rows on one side of the splitting point."""
    ends = list(accumulate(cols))
    starts = [0] + ends[:-1]

    def choices(s, h):
        # List pairs (new prefix size, window offsets). On the long
        # side always take the step consuming fewest total positions.
        i = bisect_right(ends, s)
        if i == len(ends) or cols[i] < h:
            if long_side or h == 1:
                yield s, ()
            return
        r = ends[i] - s
        if h == 1:
            yield s, ()
        elif starts[i] < s and r >= h-1:
            yield s+h-1, (s-1,)
            if long_side:
                return
        if r >= h:
            yield s+h, (s,)
        elif i+1 < len(cols) and cols[i+1] >= h:
            yield s+h, (ends[i]-h, ends[i])
        elif long_side:
            yield ends[i], (ends[i]-h,)

    # Retain one predecessor for each reachable endpoint.
    paths = [{0: None}]
    high = 0
    for h in rows:
        layer = {z: (s, win) for s in paths[-1] for z, win in choices(s, h)}
        require(layer and len(layer) == max(layer)-min(layer)+1,
                'reachable endpoints are not a nonempty interval')
        high = min(high+h-int(long_side),
                   sum(x-int(long_side) for x in cols if x >= h))
        if not long_side:
            require(max(layer) == high, 'short endpoint recurrence failed')
        paths.append(layer)
    z = max(paths[-1])
    if long_side:
        require(high == sum(cols)-len(cols) and z == sum(cols),
                'long packets did not fill')
    selected = []
    for layer in reversed(paths[1:]):
        z, win = layer[z]
        selected.append(win)
    matrix = []
    for h, win in zip(rows, reversed(selected)):
        if corrupt and len(win) == 2:
            win = win[:1]
        for offset in win:
            i = bisect_right(ends, offset)
            require(starts[i] <= offset <= ends[i]-h, 'invalid window')
        matrix.extend(sum(1 << (offset+j) for offset in win) for j in range(h))
    return matrix


def finite(cols, rows, corrupt=False):
    """Construct a finite matrix for profiles already in decreasing order."""
    B = cuts(cols, rows, 1)
    minimum = min(B.values())
    u = max(t for t in B if B[t] == minimum)
    require(u >= 2, 'invalid splitting point')
    m = sum(x >= u for x in cols)
    n = sum(x >= u for x in rows)
    left = side(cols[:m], rows[:n], True, corrupt)
    right = side(cols[m:], rows[n:], False, corrupt)
    offset = sum(cols[:m])
    return left + [x << offset for x in right]


def heads(profile):
    return [end-length for end, length in zip(accumulate(profile), profile)]


def witness(cols, rows, d_O=0, d_E=0, p=2, corrupt=False):
    """Return checked bit rows for finite and persistent coordinates over F_p."""
    cols, rows = sorted(cols, reverse=True), sorted(rows, reverse=True)
    require(min((*cols, *rows, 1)) >= 1 and min(d_O, d_E) >= 0, 'bad profile')
    matrix = finite(cols, rows, corrupt)
    row_heads = set(heads(rows))
    col_mask = sum(1 << i for i in heads(cols))
    tail = [x for i, x in enumerate(matrix) if i not in row_heads]
    require(not any(x & col_mask for x in tail), 'tail uses a head column')
    A, B = (min(cuts(cols, rows, shift).values()) for shift in (0, 1))
    require(rank(matrix, p) == A, 'full matrix rank missed first cut')
    require(rank(tail, p) == B, 'truncated matrix rank missed second cut')
    matrix.extend([0]*d_E)
    row_heads.update(range(sum(rows), len(matrix)))
    target = min(A+d_O, B+len(row_heads))
    used = 0
    for i in sorted(row_heads):
        if A+used == target:
            break
        bit = 1 << (sum(cols)+used)
        matrix[i] |= bit
        if rank(matrix, p) == A+used+1:
            used += 1
        else:
            matrix[i] ^= bit
    require(A+used == target, 'persistent augmentation failed')
    return matrix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    if parser.parse_args().negative_control:
        witness((5, 5), (4, 4, 2), corrupt=True)
        print('ERROR: omitted split window went undetected', file=sys.stderr)
        return 2
    profiles = [xs for n in range(5)
                for xs in combinations_with_replacement(range(6, 0, -1), n)]
    for cols in profiles:
        for rows in profiles:
            witness(cols, rows)
    print('PASS: F_2 simultaneous finite witnesses:', len(profiles)**2, 'pairs')
    examples = [((), ()), ((2,), (2, 2)), ((5, 5), (4, 4, 2)),
                ((5, 5), (4, 4, 4)), ((6, 5, 2, 1), (5, 4, 3, 1, 1)),
                ((9, 8, 7, 7, 5, 4), (8, 8, 8, 7, 4, 3, 2, 2, 1))]
    for p in (2, 3, 5, 7, 101):
        for cols, rows in examples:
            for d_O in (0, 1, 2, 8):
                for d_E in (0, 1, 3):
                    witness(cols, rows, d_O, d_E, p)
        print('PASS: F_{} persistent examples: {}'.format(p, 12*len(examples)))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except ValueError as error:
        print('FAIL:', error, file=sys.stderr)
        sys.exit(1)
