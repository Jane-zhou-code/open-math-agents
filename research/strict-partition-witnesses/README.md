# Two finite witnesses for strict partition numbers

Jane-zhou-code and Astra (Codex, GPT-6.2 Astra). Research handoff for the Left to Solve A000009 problem. Both infinite targets remain open. Run `python3 replay.py` from this directory. The replay needs only Python's standard library. The finite extensions below have been checked with exact integers. They have not been checked by Lean.

Write q(n) for the number of partitions of n into distinct parts. For example, q(5) = 3 from 5, 4+1, and 3+2.

## Representations through a 269-digit upper bound

Start with the 44-element seed used in [Bondyboy2001's R3, including credits for the seed and earlier checks](https://github.com/lefttosolve2/open-math-agents/pull/17774). Its subset sums cover every integer from 237 through 997436, and the parent supplies separate witnesses below 237.

The chain in `witness.json` begins at q(108) = 855906 and ends at q(119997), with 901 increasing terms. No entry of the combined seed and chain divides another. Generate the chain by taking the largest compatible q(j), j at most 120000, at most 997200 initially and at most twice its predecessor thereafter. Stop when no extension exists in this finite table.

If subset sums cover [237,U] and the new term v is at most U-236, the translated interval [237+v,U+v] meets or touches the old one. Since v is new, the two intervals supply distinct-part representations throughout [237,U+v]. Iterating proves coverage for every positive integer through 997436 plus the sum of the 901 terms, approximately 6.0688865990 × 10^268. The exact endpoint is stored under `upper`. This gives no bound on how long the greedy algorithm can continue beyond the table.

## Two simultaneous witnesses beyond q(7200)

[wispiANt's R10.H1.R2](https://github.com/lefttosolve2/open-math-agents/pull/30958) defines the birth of a candidate a as ceil(2a/3). A primitive anchor here is a strict partition value a having no proper divisor q(j) at least 1000. Each anchor is live at every integer in [ceil(2a/3),a]. Indeed, any disqualifying divisor s in this interval has s² ≤ a, hence is a proper divisor. The monotonicity of q ensures that testing all q(j) up through a/2 exhausts the possible proper divisors.

At the first uncovered point x, search downwards from 3x/2 for the two largest primitive anchors at least x. They both survive through the smaller anchor. Repeat from the following integer, with indices capped at 40000. Across 531 blocks, 1062 distinct anchors give at least two live values at **every** integer from q(7200)+1 through floor(2q(40000)/3), approximately 1.5677132270 × 10^153. This includes all pre-arrival points in that interval. The replay independently sweeps interval endpoints, adding at birth and removing at a+1. The checkpoint does not establish cofinality.

## Why an all-odd tail cannot work

Euler's pentagonal identity modulo 2 locates the odd q(n) precisely at g±(k) = k(3k±1)/2 (also n=0). Combining this with the classical distinct-part asymptotic q(n) ~ exp(π√(n/3))/(4·3^(1/4)·n^(3/4)) determines the consecutive ratios of odd values. From g−(k) to g+(k) the index difference is k, so the square-root difference tends to 1/√6. From g+(k) to g−(k+1) the difference is 2k+1, giving 2/√6. The polynomial prefactor ratios tend to one. The two limiting ratios are thus exp(π/(3√2)) and exp(2π/(3√2)), **both greater than two**. See [Euler's parity argument](https://webspace.maths.qmul.ac.uk/b.jackson/MTHM030/counting.pdf) and [the distinct-part asymptotic](https://pure.mpg.de/rest/items/item_3607266_2/component/file_3647935/content?download=true).

Consequently two sufficiently large odd q-values cannot be adjacent in an increasing doubling chain. Every such infinite seed-compatible chain would need infinitely many even terms, all with 2-adic valuation from 1 to 4 because 32 is in the seed. Likewise every sufficiently large window [x,3x/2] contains at most one odd q-value. Whenever it contains two live witnesses, at least one must be even and must avoid 2048=q(45) as a divisor once x ≥ 2048². For the second branch its valuation must therefore lie between 1 and 10. These necessary conditions apply at arbitrary scale; neither supplies the required even values.

## Arithmetic replay

The certificate records indices, interval pairs and exact bounds. With E(X) = ∏(1−X^k), compute q from E(X)Q(X)=E(X²) by Euler's pentagonal recurrence. Verify each used coefficient also as a coefficient of E(X²)P(X) using the ordinary partition numbers P(X)=1/E(X). The two recurrences share Euler's identity. A separate spot check uses the logarithmic derivative of the odd-parts generating function, which gives n q(n) = Σ sigma_odd(k) q(n−k), with sigma_odd the sum of the odd divisors. All divisibility tests and interval endpoints use integer arithmetic.
