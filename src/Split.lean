import RestrictionProduct
import Mathlib.Algebra.BigOperators.Fin
namespace ATG.R8Split
open scoped Matrix BigOperators Kronecker
theorem matrix_residual {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O]
    (X Z : Matrix O I ℤ) (U V : Matrix I O ℤ)
    (K : Matrix I I ℤ) (i : O)
    (h : X*K*Zᵀ = Matrix.stdBasisMatrix i i (1 : ℤ)) :
    K - U*(Matrix.stdBasisMatrix i i (1 : ℤ))*Vᵀ =
    (1-U*X)*K + U*X*K*(1-V*Z)ᵀ := by
  rw [← h, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  abel
#print axioms matrix_residual

theorem split_data {I M O : Type*} [Fintype I] [Fintype M] [Fintype O]
    [DecidableEq I] [DecidableEq O] (T : M → Matrix I I ℤ)
    (X Z : Matrix O I ℤ) (C : Matrix O M ℤ)
    (h : ∀ i, X * ATG.Slices.contraction T C i * Zᵀ = Matrix.stdBasisMatrix i i (1 : ℤ)) :
    let D := ∑ i, ATG.Slices.contraction T C i
    let U := D * Zᵀ
    let V := Dᵀ * Xᵀ
    X * U = 1 ∧ Z * V = 1 ∧
    ∀ i, ATG.Slices.contraction T C i - U * (Matrix.stdBasisMatrix i i (1 : ℤ)) * Vᵀ =
      (1 - U * X) * ATG.Slices.contraction T C i +
      U * X * ATG.Slices.contraction T C i * (1 - V * Z)ᵀ := by
  classical
  dsimp only
  have hdiag : (∑ i : O, Matrix.stdBasisMatrix i i (1 : ℤ)) = 1 := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply, Matrix.stdBasisMatrix, Matrix.one_apply]
    · simp [Matrix.sum_apply, Matrix.stdBasisMatrix, Matrix.one_apply, hab,
        show ∀ i : O, ¬ (i = a ∧ i = b) from
          fun i hh => hab (hh.1.symm.trans hh.2)]
  have hsum : X * (∑ i : O, ATG.Slices.contraction T C i) * Zᵀ = 1 := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    simpa only [h] using hdiag
  let D := ∑ i : O, ATG.Slices.contraction T C i
  change X * (D * Zᵀ) = 1 ∧ Z * (Dᵀ * Xᵀ) = 1 ∧ _
  constructor
  · exact (Matrix.mul_assoc _ _ _).symm.trans hsum
  constructor
  · have ht := congrArg Matrix.transpose hsum
    simpa [D, Matrix.transpose_mul, Matrix.mul_assoc] using ht
  · intro i
    exact matrix_residual X Z (D*Zᵀ) (Dᵀ*Xᵀ) (ATG.Slices.contraction T C i) i (h i)
#print axioms split_data
end ATG.R8Split
