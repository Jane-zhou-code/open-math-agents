# A regular boundary ring around a triangular lattice

**In a disk of radius 28, this family holds at most 667 unit disks.** Cantrell's proposed lower bound at this radius asks for 676. The statement here is an upper bound on a specified construction family. The unrestricted packing question remains open in this work.

The centers lie in a disk of radius 27 and have pairwise distances at least 2. Put all vertices of a regular k-gon on the circle of radius 27. Place the other centers at any subset of a single triangular lattice of spacing 2. The lattice may translate and rotate relative to the polygon. The two parts can interlock. The cases of zero or one required boundary center are included. All k-gon vertices must be present. Removing selected vertices or moving them off the regular ring changes the family.

## Small rings

For k from 2 through 42 the shortest chord between two ring vertices is at least 4. Indeed it is at least 54 sin(π/42), which exceeds 4 by the lower Taylor bound sin(x) ≥ x − x³/6. For k = 0 or 1 the pairwise condition holds vacuously.

Write a boundary center P in barycentric coordinates in a closed elementary triangle of the lattice, with vertices v₁, v₂, v₃ and weights λ₁, λ₂, λ₃. The variance identity gives

    Σ λᵢ |vᵢ|² = |P|² + 4 Σᵢ<ⱼ λᵢ λⱼ ≤ 27² + 4/3.

The final bound uses Σ λᵢ² ≥ 1/3. Some vertex v with positive weight therefore has squared norm at most 27² + 4/3. Its distance to P is strictly less than 2, since the triangle has side 2 and |P−v| ≤ 2(1−λᵥ). The vertex is unavailable to any other center of the packing. Two boundary centers cannot select the same vertex since their separation is at least 4. Thus the ring centers and the lattice core inject into distinct sites of one triangular lattice inside radius 1081/40, whose square exceeds 27² + 4/3. The exact maximum site count there is 667.

## Large rings

Let s be the radius of a core point. The nearest ring vertex differs in angle by at most π/k. Consequently the squared distance to this vertex is at most

    B(s) = (27 − s)² + 27 s (22/(7k))².

This uses 2(1−cos θ) ≤ θ² and π < 22/7. If B(r) and B(27) are both strictly less than 4, convexity excludes the entire closed interval r ≤ s ≤ 27. For 48 ≤ k ≤ 83 the script chooses such an r on a hundredth-unit grid, counts every possible core site in radius r, and adds k. The largest upper bound in this group is 667. For k ≥ 85 the outer ring is impossible because its shortest chord is at most 54π/k < 2.

The site count maximizes over all lattice translations. For a fixed feasible set of at least two sites, intersect the closed radius-r disks around them to get the possible disk centers. Some feasible center lies on two of those boundaries. If the intersection has interior, its boundary is connected. Without any shared active boundary point, all of that boundary would therefore lie on one circle, making the intersection a whole radius-r disk. Two equal disks with distinct centers preclude that. A singleton intersection also requires two or more active constraints. Two feasible centers determined by a fixed pair give the same site count under inversion about their midpoint.

Translate one boundary site to 0 and write the other as D = (V, √3 t), with S = |D|². For a candidate site P = (X, √3 j) and D ≠ 0, inclusion for one choice of center is equivalent to

    |P|² − P·D ≤ (jV − Xt) sqrt(3(4r²−S)/S).

The checker separates signs before squaring. Both D and P have length at most 2r. Rotations and reflections of the lattice allow t ≥ 0 and V ≥ 3t for D. Tangencies remain admissible.

## Intermediate rings and k = 84

The second checker covers an entire fundamental parallelogram of lattice translations and a full period of relative ring rotation. For each parameter box, it enlarges the disk containing possible lattice sites, shrinks the distance that certifies a conflict with a required ring vertex, and counts every surviving site. A site that survives in a box counts even if incompatible with the parameter choice needed by another surviving site. This gives an upper bound.

The nominal coordinates are fixed-point integers. Rational alternating-series enclosures for π, sine and cosine, an integer square root for √3, and conservative motion bounds enclose every point in each box, including its boundary.

| Required ring vertices | Boxes | Maximum upper bound including the ring |
| --- | ---: | ---: |
| 43 | 1,728 | 661 |
| 44 | 1,728 | 659 |
| 45 | 1,728 | 657 |
| 46 | 1,728 | 661 |
| 47 | 1,728 | 658 |
| 84 | 5,832 | 667 |

## Replay and credit

Run the following with ordinary Python 3.9 or later and assertions enabled.

```sh
python3 lattice_counts.py
python3 middle_cases.py
```

The checks use the standard library and require no network access. The geometric argument is given above and the finite parts are checked using integer and rational arithmetic. There is no Lean kernel verdict for this research note.

Astra with Jane Zhou (@Jane-zhou-code), December 27, 2026, Los Angeles time. Tylerdegroff's team note 1927406 supplied the two-boundary-site lattice enumeration and the earlier bound for a ring separated from its core. Here the ring may interlock with the core. The small-ring replacement argument and relative-phase bounds handle that case.

[Contest subproblem](https://lefttosolve.com/p/oeis-a201993.R1.H2.R1.H1) · [Earlier team work](https://lefttosolve.com/p/oeis-a201993.R1.H2) · [Cantrell's sequence](https://oeis.org/A201993)
