import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/- Counts zero columns of a split-surjective reduction. No assertion that
arbitrary integral equations retain their rank after reduction. -/
namespace TomovR9
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000

theorem zero_columns {F P O : Type*} [Field F] [Fintype P] [Fintype O]
    [DecidableEq P] [DecidableEq O] (A : Matrix P O F) (B : Matrix O P F)
    (hab : A*B=1) (J : Finset O) (hj : ∀ o ∈ J, ∀ r, A r o = 0) :
    J.card + Fintype.card P ≤ Fintype.card O := by
  classical
  have surj : Function.Surjective A.mulVecLin := by
    intro y
    refine ⟨B *ᵥ y, ?_⟩
    change A *ᵥ (B *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
  have dim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at dim
  let u : ↥J → O → F := fun i => Pi.single (i:O) 1
  have hu : LinearIndependent F u := by
    exact (Pi.linearIndependent_single_one O F).comp (fun j : ↥J => (j:O)) Subtype.val_injective
  have hm (i : ↥J) : u i ∈ LinearMap.ker A.mulVecLin := by
    change A *ᵥ (Pi.single (i:O) 1) = 0
    rw [Matrix.mulVec_single_one]; funext r; exact hj i i.2 r
  have hh := Submodule.finrank_mono (show Submodule.span F (Set.range u) ≤ LinearMap.ker A.mulVecLin
    from Submodule.span_le.mpr (by rintro x ⟨i,rfl⟩; exact hm i))
  rw [finrank_span_eq_card hu, Fintype.card_coe] at hh
  omega

/-- A quotient which kills ker X factors through X. In particular the
compressed-column map HU already has the integral right inverse XE. -/
theorem support_section {P O S : Type*} [Fintype P] [Fintype O] [Fintype S]
    [DecidableEq P] (H : Matrix P S ℤ) (E : Matrix S P ℤ)
    (X : Matrix O S ℤ) (U : Matrix S O ℤ)
    (hf : (H*U)*X=H) (he : H*E=1) : (H*U)*(X*E)=1 := by
  rw [←Matrix.mul_assoc, hf, he]

theorem split_mod_zero_columns {P O : Type*} [Fintype P] [Fintype O]
    [DecidableEq P] [DecidableEq O] (p : ℕ) [Fact p.Prime]
    (A : Matrix P O ℤ) (B : Matrix O P ℤ) (hab : A*B=1) (J : Finset O)
    (hj : ∀ o ∈ J, ∀ r, (p:ℤ) ∣ A r o) : J.card + Fintype.card P ≤ Fintype.card O := by
  let f : ℤ →+* ZMod p := Int.castRingHom _
  have h : A.map f * B.map f = 1 := by
    rw [←Matrix.map_mul, hab, Matrix.map_one f (map_zero f) (map_one f)]
  apply zero_columns (F := ZMod p) (P := P) (O := O) (A.map f) (B.map f) h J
  intro o ho r
  change ((A r o : ℤ) : ZMod p) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A r o) p).mpr (hj o ho r)

#print axioms zero_columns
#print axioms support_section
#print axioms split_mod_zero_columns
end TomovR9
