import Tail
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace TomovR9
open scoped Matrix BigOperators

/-- A split integral frame of *actual* annihilating tail rows, with a
single numerical codimension bound, simultaneously usable at 2,3,5. -/
theorem tail_frame {D k : ℕ} (b : Fin k → Fin 3 → Fin D → ℤ) :
    ∃ (a : ℕ) (P : Matrix (Fin a) (Fin D) ℤ) (E : Matrix (Fin D) (Fin a) ℤ),
      D ≤ a+3*k ∧ P*E=1 ∧ ∀ i, P i ∈ LinearMap.ker (eqMap b) := by
  classical
  let f := eqMap b
  let K := LinearMap.ker f
  let a := Module.finrank ℤ K
  obtain ⟨g,hg⟩ := tail_split b
  have hg' (y : LinearMap.range f) : f.rangeRestrict (g y) = y :=
    LinearMap.congr_fun hg y
  let retract : (Fin D → ℤ) →ₗ[ℤ] K :=
    (LinearMap.id - g.comp f.rangeRestrict).codRestrict K (by
      intro x
      change f (x - g (f.rangeRestrict x)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val (hg' (f.rangeRestrict x))).symm)
  have hr (x : K) : retract (x : Fin D → ℤ) = x := by
    apply Subtype.ext
    change (x : Fin D → ℤ) - g (f.rangeRestrict x) = x
    have hx : f.rangeRestrict x = 0 := Subtype.ext x.property
    rw [hx,map_zero,sub_zero]
  let e : K ≃ₗ[ℤ] (Fin a → ℤ) := (Module.finBasis ℤ K).equivFun
  let inc := K.subtype.comp e.symm.toLinearMap
  let ret := e.toLinearMap.comp retract
  have hi : ret.comp inc = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e (retract ((e.symm x : K) : Fin D → ℤ)) = x
    rw [hr, e.apply_symm_apply]
  let P : Matrix (Fin a) (Fin D) ℤ := (LinearMap.toMatrix' inc)ᵀ
  let E : Matrix (Fin D) (Fin a) ℤ := (LinearMap.toMatrix' ret)ᵀ
  refine ⟨a,P,E,?_,?_,?_⟩
  · have hdim := K.finrank_quotient_add_finrank
    have hc := tail_corank_le b
    change Module.finrank ℤ ((Fin D→ℤ) ⧸ K) ≤ 3*k at hc
    change Module.finrank ℤ ((Fin D→ℤ) ⧸ K) + a = _ at hdim
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
    omega
  · have h := congrArg (fun h => (LinearMap.toMatrix' h)ᵀ) hi
    simpa only [P,E,LinearMap.toMatrix'_comp, Matrix.transpose_mul, LinearMap.toMatrix'_id,
      Matrix.transpose_one] using h
  · intro i
    let x : Fin a → ℤ := fun j => if j = i then 1 else 0
    have hd : P i = ((e.symm x : K) : Fin D → ℤ) := by
      funext j
      change (LinearMap.toMatrix' inc) j i = _
      rw [LinearMap.toMatrix'_apply]
      rfl
    rw [hd]
    exact (e.symm x).property

/-- The integer kernel of a genuine coordinate surjection has exactly k
basis vectors when m+k=N. -/
theorem outer_ker_size {I O : Type} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (X : Matrix O I ℤ) (U : Matrix I O ℤ)
    (h : X*U=1) :
    Fintype.card O + Module.finrank ℤ (LinearMap.ker X.mulVecLin) = Fintype.card I := by
  have surj : Function.Surjective X.mulVecLin := by
    intro y
    refine ⟨U *ᵥ y,?_⟩
    change X *ᵥ (U *ᵥ y) = y
    rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  have dim := (LinearMap.ker X.mulVecLin).finrank_quotient_add_finrank
  rw [X.mulVecLin.quotKerEquivOfSurjective surj |>.finrank_eq] at dim
  simpa only [Module.finrank_fintype_fun_eq_card] using dim

#print axioms tail_frame
#print axioms outer_ker_size
end TomovR9
