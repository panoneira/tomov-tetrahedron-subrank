# Exact claims in the release

The quantifier `n > 0` below ranges over positive integers. A restriction to size
`m` means *three arbitrary integer matrices* on the vertex, edge and face axes,
giving the standard three-way unit diagonal. The middle matrix is allowed to couple
all edge words. `W4` has four outer coordinates on each side, not three independent
surrogate coordinates. Its grouped power is defined by multiplying the six signed
slice entries coordinatewise at each of the n positions.

| Declaration (namespace `TomovR9`) | Statement or purpose |
|---|---|
| `W4_source_formula` | For all edge labels e and both outer indices i, j, the concrete slice entry equals the oriented edge difference times its complementary-face difference and signed weight. |
| `original_slice_six` | The admissible contractions of a diagonal label force a side on which all components are divisible by 2, 3, or 5. |
| `grouped_gap` | For an actual integral diagonal restriction of the reduced fixed first factor times an arbitrary same-size integer tail, the six-set count forces the uniform deficit. |
| `tomov_all_positive_powers` | For every n > 0, m ≥ 0, if the actual W4 power admits an integral diagonal restriction of size m, then m ≤ 3ⁿ − floor((3ⁿ+48)/49) and 49m ≤ 48·3ⁿ. |
| `attains_subrank` | For every n ≥ 0 the supremum of attainable m is itself attainable. |
| `tomov_subrank_gap` | For every n > 0 the same two inequalities hold with m equal to the true integer subrank Qₙ. Here floor((3ⁿ+48)/49) = ceil(3ⁿ/49). |
| `relative_gap` | For every n > 0, Qₙ/3ⁿ ≤ 48/49 as an inequality of real numbers. |
| `tomov_limsup_gap` | The real sequence Qₙ/3ⁿ has limsup at most 48/49. No convergence assumption. |
| `tomov_not_tendsto_one` | The real sequence Qₙ/3ⁿ does **not** tend to 1 as n tends to infinity. |

**Not claimed or required:** that Qₙ/3ⁿ converges, that its limsup equals
48/49, that the constant is optimal, any stronger numerical candidate,
any analogous theorem for all tetrahedra, or an absolute claim of priority.
The original paper supplies the definitions, one-factor rigidity, Q₁ = 2,
Q₂ = 8 and the nth-root limit of 3. These background results are not claimed
as new, and the new bound does not use a finite list of values to extrapolate.
