# Independent verification

The original frozen research archive was independently read, checked and built
with Lean 4.19.0, warnings as errors, using Mathlib at commit
c44e0c8ee63ca166450922a373c7409c5d26b00b.

* All 96 signed integer tensor entries independently match the original example.
* The paper proof and exact first question in Tomov v1 section 9.3 were checked.
* All 18 Lean source modules were rebuilt in a fresh temporary directory;
  the final result was "Checks passed." The axiom reports use only propext,
  Classical.choice and Quot.sound.
* A targeted public literature search on 27 December 2026 did not find this
  exact result for this fixed tensor. This is not a guarantee of priority.

The Chinese report and the complete independent compiler log are included.
This is an AI-assisted independent check, not human journal peer review.

The report refers to the pre-release frozen archive. The public release retains
the identical Lean sources and the mathematical content, with publication
attribution, licensing and documentation changes. SHA256SUMS in the public
release covers the exact public files.
