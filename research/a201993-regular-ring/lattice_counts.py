"""Integer and rational checks for the small and large ring cases.

Run with Python 3.9 or later. See README.md for the geometric reductions.
The two-boundary-site enumeration follows the method in the contest team's
note 1927406 by tylerdegroff. The angular covering and small-ring replacement
are the additional steps for an interlocking regular boundary ring.
"""

from fractions import Fraction
from functools import lru_cache
from math import isqrt


def lattice_points(diameter_squared):
    limit = diameter_squared.numerator // diameter_squared.denominator
    max_row = isqrt(limit // 3)
    for row in range(-max_row, max_row + 1):
        max_x = isqrt(limit - 3 * row**2)
        for x in range(-max_x, max_x + 1):
            if (x - row) % 2 == 0:
                yield x, row, x*x + 3*row*row


def signed_comparison(e, b, denominator, radicand):
    """Compare e <= b * sqrt(radicand / denominator), retaining tangencies."""
    if b == 0 or radicand == 0:
        return e <= 0
    if e <= 0 <= b:
        return True
    if b < 0 <= e:
        return False
    left = e*e * denominator
    right = b*b * radicand
    return left <= right if b > 0 else left >= right


@lru_cache(None)
def maximum_sites(radius):
    diameter_squared = 4 * radius**2
    points = list(lattice_points(diameter_squared))
    maximum = 0
    for v, t, length_squared in points:
        if length_squared == 0 or t < 0 or v < 3*t:
            continue
        denominator = diameter_squared.denominator * length_squared
        radicand = 3 * (diameter_squared.numerator - denominator)
        count = sum(
            signed_comparison(norm_squared - x*v - 3*j*t, j*v - x*t,
                              denominator, radicand)
            for x, j, norm_squared in points
        )
        maximum = max(count, maximum)
    return maximum


def large_ring_cutoff(k):
    def squared_distance_bound(s):
        return (27 - s)**2 + 27*s*Fraction(22, 7*k)**2

    for hundredths in range(2500, 2701):
        cutoff = Fraction(hundredths, 100)
        if max(squared_distance_bound(cutoff), squared_distance_bound(27)) < 4:
            return cutoff
    raise AssertionError(f"No radial cutoff for k={k}")


if __name__ == "__main__":
    # Verify the fractional inequalities used in the geometry. The classical
    # bounds on pi used here are 333/106 < pi < 22/7.
    lower_sine = Fraction(333, 106*42) - Fraction(22, 7*42)**3 / 6
    assert 54 * lower_sine > 4
    assert 54 * Fraction(22, 7*85) < 2
    upper_radius = Fraction(1081, 40)
    assert upper_radius**2 >= 27**2 + Fraction(4, 3)
    small = maximum_sites(upper_radius)
    assert small == 667
    print(f"k=0..42: at most {small}")
    large = []
    for k in range(48, 84):
        cutoff = large_ring_cutoff(k)
        core = maximum_sites(cutoff)
        large.append(k + core)
        print(f"k={k}: cutoff {cutoff}, lattice sites <= {core}, total <= {k+core}")
    assert max(large) == 667
