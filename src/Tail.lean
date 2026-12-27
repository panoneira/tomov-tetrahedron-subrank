import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import CoreLift

/- The tail equations literally have one row per outer block and kernel basis
   vector. None of these statements assumes rank is preserved by reduction of
   the integer equations. -/
namespace TomovR9
open scoped Matrix BigOperators
noncomputable def eqMap {D k : ℕ} (b : Fin k → Fin 3 → Fin D → ℤ) :
    (Fin D → ℤ) →ₗ[ℤ] (Fin 3 × Fin k → ℤ) :=
    Matrix.mulVecLin (fun r j => b r.2 r.1 j : Matrix (Fin 3 × Fin k) (Fin D) ℤ)

theorem eqMap_apply {D k : ℕ} (b : Fin k → Fin 3 → Fin D → ℤ)
    (a : Fin D → ℤ) (r : Fin 3 × Fin k) :
    eqMap b a r = ∑ j, b r.2 r.1 j * a j := rfl

/-- The annihilator of these actual equations is saturated over the integers. -/
theorem tail_saturated {D k : ℕ} (b : Fin k → Fin 3 → Fin D → ℤ)
    (s : ℤ) (hs : s ≠ 0) (v : Fin D → ℤ) :
    s • v ∈ LinearMap.ker (eqMap b) → v ∈ LinearMap.ker (eqMap b) := by
  intro h
  change eqMap b (s • v) = 0 at h
  rw [map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left hs

/-- The quotient by the tail annihilator has integral rank at most 3k. -/
theorem tail_corank_le {D k : ℕ} (b : Fin k → Fin 3 → Fin D → ℤ) :
    Module.finrank ℤ ((Fin D → ℤ) ⧸ LinearMap.ker (eqMap b)) ≤ 3*k := by
  calc
    _ = Module.finrank ℤ (LinearMap.range (eqMap b)) := (eqMap b).quotKerEquivRange.finrank_eq
    _ ≤ Module.finrank ℤ (Fin 3 × Fin k → ℤ) := Submodule.finrank_le _
    _ = 3*k := by simp

/-- Independent integer right inverse onto the *integer image* of the block
equations. Thus the kernel is a split submodule before any reduction. -/
theorem tail_split {D k : ℕ} (b : Fin k → Fin 3 → Fin D → ℤ) :
    ∃ g : LinearMap.range (eqMap b) →ₗ[ℤ] (Fin D → ℤ),
      (eqMap b).rangeRestrict.comp g = LinearMap.id :=
    (eqMap b).rangeRestrict.exists_rightInverse_of_surjective (eqMap b).range_rangeRestrict

/-- The input is now a genuine pair of integer matrices, not an assumed
mod-p lifting theorem. Applies to X,U and Z,V furnished by R8 split_data. -/
theorem matrix_kernel_reduction {n m : ℕ} (p : ℤ)
    (X : Matrix (Fin m) (Fin n) ℤ) (U : Matrix (Fin n) (Fin m) ℤ) (hXU : X*U=1)
    (v : Fin n → ℤ) :
    (∀ i, p ∣ (X *ᵥ v) i) ↔
      ∃ z : Fin n → ℤ, (∀ i, (X *ᵥ z) i = 0) ∧ ∀ j, p ∣ (v j-z j) := by
  apply integralKernelReductionIff p (fun w => X *ᵥ w) (fun w => U *ᵥ w) _ _ v
  · intro w z i
    change (X *ᵥ (w - p • z)) i = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    rfl
  · intro b
    change X *ᵥ (U *ᵥ b) = b
    rw [Matrix.mulVec_mulVec,hXU,Matrix.one_mulVec]

/-- If independent inactive columns lie inside H and their span avoids the
kernel K, at most dim H - dim K can be inactive. -/
theorem inactive_budget {F E I : Type*} [Field F] [AddCommGroup E] [Module F E]
    [Module.Finite F E] [Fintype I] (H K : Submodule F E) (u : I → E)
    (hu : LinearIndependent F u) (hK : K ≤ H) (hm : ∀ i, u i ∈ H)
    (hd : Disjoint (Submodule.span F (Set.range u)) K) :
    Fintype.card I + Module.finrank F K ≤ Module.finrank F H := by
  have incl : Submodule.span F (Set.range u) ⊔ K ≤ H :=
    sup_le (Submodule.span_le.mpr (by rintro x ⟨i,rfl⟩; exact hm i)) hK
  have h := Submodule.finrank_mono incl
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (Set.range u)) K
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_eq_card hu] at eq
  rw [← eq]
  exact h

#print axioms eqMap_apply
#print axioms tail_saturated
#print axioms tail_corank_le
#print axioms tail_split
#print axioms matrix_kernel_reduction
#print axioms inactive_budget
end TomovR9
