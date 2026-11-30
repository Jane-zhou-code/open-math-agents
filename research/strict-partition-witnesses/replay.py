"""Replay the finite strict-partition witnesses. Python 3.9+, standard library."""
import bisect
import json
from pathlib import Path

LIMIT = 120_000
WINDOW_LIMIT = 40_000
SEED = [18, 22, 27, 32, 38, 46, 89, 104, 122, 142, 165, 222, 296, 340,
        390, 585, 668, 982, 1113, 1816, 2590, 2910, 3658, 4097, 4582, 5718,
        6378, 7108, 7917, 8808, 12076, 13394, 16444, 20132, 27130, 29927,
        48446, 58499, 64234, 84756, 101698, 111322, 159046, 189586]


def check(condition, why):
    if not condition:
        raise ValueError(why)


def pentagonal_terms(n):
    terms = []
    k = 1
    while k * (3*k-1) // 2 <= n:
        for h in (k*(3*k-1)//2, k*(3*k+1)//2):
            if h <= n:
                terms.append((h, (-1)**k))
        k += 1
    return terms


def coefficients(n, terms, rhs):
    # Multiply the desired series by E(X) = product (1-X^k).
    pos = [h for h, sign in terms if sign < 0]
    neg = [h for h, sign in terms if sign > 0]
    a = [1]
    for i in range(1, n+1):
        value = rhs.get(i, 0)
        for h in pos:
            if h > i:
                break
            value += a[i-h]
        for h in neg:
            if h > i:
                break
            value -= a[i-h]
        a.append(value)
    return a


def replay():
    data = json.loads(Path(__file__).with_name('witness.json').read_text())
    terms = pentagonal_terms(LIMIT)
    q = coefficients(LIMIT, terms, {2*h: s for h, s in terms})
    p = coefficients(LIMIT, terms, {})
    check(all(x <= y for x, y in zip(q, q[1:])), 'coefficient order')
    chain = data['indices']
    blocks = data['blocks']
    used = set(chain) | {j for pair in blocks for j in pair} | {7200, WINDOW_LIMIT}
    for j in used:
        # Q(X) = E(X^2) P(X) is a second computation of each certificate value.
        check(q[j] == p[j] + sum(s*p[j-2*h] for h, s in terms if 2*h <= j),
              ('coefficient', j))
    # Independent spot checks using n*q(n) = sum sigma_odd(k)*q(n-k).
    # This identity follows from the logarithmic derivative of the odd-parts product.
    sigma = [0]*(LIMIT+1)
    for d in range(1, LIMIT+1, 2):
        for k in range(d, LIMIT+1, d):
            sigma[k] += d
    for j in sorted(used)[::50] + [max(used)]:
        check(j*q[j] == sum(sigma[k]*q[j-k] for k in range(1, j+1)), ('odd parts', j))

    values = [q[j] for j in chain]
    check(values[0] <= 997200, 'first step')
    check(all(x < y <= 2*x for x, y in zip(values, values[1:])), 'chain growth')
    whole = SEED + values
    check(whole == sorted(set(whole)), 'order and distinctness')
    check(all(y % x for i, x in enumerate(whole) for y in whole[i+1:]), 'divisibility')
    check(all(s in q[:91] for s in SEED), 'seed membership')
    mask = 1
    for s in SEED:
        mask |= mask << s
    width = 997200
    check(((mask >> 237) % (1 << width)) == (1 << width)-1, 'seed coverage')
    for value in values:
        check(value <= width, 'translated intervals overlap or touch')
        width += value
    check(width+236 == data['upper'], 'representation bound')

    start = q[7200]+1
    end = 2*q[WINDOW_LIMIT]//3
    check((start, end) == (data['tail_start'], data['tail_endpoint']), 'window endpoints')
    anchors = {j for pair in blocks for j in pair}
    events = {start: 0, end: 0}
    for j in anchors:
        a = q[j]
        first = bisect.bisect_left(q, 1000)
        last = bisect.bisect_right(q, a//2)
        check(all(a % q[k] for k in range(first, last)), ('proper divisor', j))
        enter, leave = (2*a+2)//3, a+1
        events[enter] = events.get(enter, 0)+1
        events[leave] = events.get(leave, 0)-1
    check(len({q[j] for j in anchors}) == len(anchors), 'distinct anchors')
    active = 0
    for x, delta in sorted(events.items()):
        active += delta
        if start <= x <= end:
            check(active >= 2, ('double coverage', x))
    print(len(values), 'chain terms; representation upper bound', width+236)
    print(len(anchors), 'distinct anchors; double coverage inclusive', start, end)


if __name__ == '__main__':
    replay()
