# A uniform deficit in the integral subrank of powers of a weighted tetrahedron

An AI-assisted research note initiated and released by **SOLIDLUSION**, with a machine-checked result. This is a public preprint, not a peer-reviewed journal publication. No optimality or absolute priority is asserted.

**Question addressed:** [L. P. Tomov, §9.3, p.25](https://hexagonmath.org/pdf/2612.06018v1#page=25)
asks if the integral subrank of the powers of the weighted tetrahedron from
§7, divided by 3^n, tends to one.

**Answer:** no. For every positive n, the integral subrank is at most
3^n − ceil(3^n/49). This also proves a uniform upper relative bound of 48/49.
This result does not give the exact limiting density or its existence. It does
not contradict the preprint's known nth-root growth rate 3.

## Where to begin

* The paper is `paper/tomov-tetrahedron-note.pdf` and editable LaTeX is beside it.
* `src/Semantics.lean`: signed orientation and coordinates of the six original
  weighted edges (7.1),(7.3), with entrywise proof for W4.
* `src/VerifiedCore.lean`: concrete 4x4 slices and their reduced 3x3 slices;
  symbolically verified divisibility of rank-one slice combinations.
* `src/Frame.lean`, `src/Basis.lean`, `src/Budget.lean`: integer splitting,
  simultaneous legal tail-frame construction, and finite-field zero-column budget.
* `src/Six.lean`, `src/Contraction.lean`: independent left/right contractions
  of *arbitrary* middle coefficients and the six-set cover.
* `src/GroupGap.lean`: the uniform bound for a genuine diagonal restriction of
  W3 times an arbitrary simultaneous integer tail.
* `src/Embed.lean`, `src/AllPowers.lean`: compression of the actual W4 and its
  genuine Kronecker powers, reindexing all positive degrees.
* `src/Limit.lean`: the integer subrank is the maximum of all attainable
  diagonal sizes. Proof it is attained; integer and real bounds; the literal real limsup
  inequality (`tomov_limsup_gap`); explicit
  negation of the proposed real limit (`tomov_not_tendsto_one`).
* `audit.log` records compiler results; `semantics.log` independently records
  the coordinate-formula check. `SHA256SUMS` records the included sources,
  documents and logs, not toolchain binaries or the archive itself.

## Reproduce

The deliberately small package contains source rather than prebuilt private
proof objects. Use Lean **4.19.0** (official compiler commit
`6caaee842e94`), and Mathlib git revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. On a machine with elan,
git and network access, run from this directory:

```sh
lake update
lake exe cache get
lake env bash check.sh
```

Alternatively, use an existing prebuilt checkout at that exact revision:

```sh
PATH=/path/to/lean-4.19.0/bin:$PATH MATHLIB_ROOT=/absolute/path/to/mathlib4 bash check.sh
```

The audit runs each file with warnings treated as errors in a fresh temporary
directory. No project-level .olean is loaded from the archive. The compiler
uses official prebuilt dependencies; the trust assumptions are the Lean kernel,
the standard Mathlib environment and those pinned distributions. The public
source can also be rebuilt from scratch in one's own toolchain. The final
axiom report consists only of propext, Classical.choice and Quot.sound; no
project theorem, arithmetic conclusion, oracle, or assertion about tensors is
postulated. Runtime kernel “decide” is used for small finite exact computations;
the final quantitative theorem is not established by checking finitely many n.

## Provenance

The tensor, problem and its formerly known results are from [Tomov, v1, 22
December 2026](https://hexagonmath.org/2612.06018v1). The proof and accompanying Lean sources were developed with substantial AI assistance. A separate AI reviewer independently reconstructed the 96 entries of the six slices, checked the paper argument, verified the exact archive, and rebuilt all 18 Lean modules from an empty directory with the pinned dependency revision. The review is not human peer review. The public literature search on 27 December 2026 did not locate the same result for this particular tensor; this does not establish absolute priority.

## Attribution and license

- Initiated and released by **SOLIDLUSION**; substantial AI assistance in research, writing, formalization and independent checking.
- Lean source and scripts: MIT (see LICENSE).
- Manuscript: CC BY 4.0 (see paper/LICENSE.md).
- The original problem and known results are credited to L. P. Tomov, cited above.

To cite this note: SOLIDLUSION, *A uniform deficit in the integral subrank of powers of a weighted tetrahedron*, AI-assisted research note, 27 December 2026, version 1.0.0.
