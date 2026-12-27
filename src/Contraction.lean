import RestrictionProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
namespace TomovR9.Contract
open scoped Matrix Kronecker BigOperators
def rows {D : Type*} (a : D → ℤ) : Matrix (Fin 3) (Fin 3 × D) ℤ :=
  fun i j => if j.1 = i then a j.2 else 0

theorem left_eval {D B : Type*} [Fintype D] (a : D → ℤ)
    (M : Matrix (Fin 3 × D) B ℤ) (i : Fin 3) (j : B) :
    (rows a * M) i j = ∑ u, a u * M (i,u) j := by
  classical
  simp [rows, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel]

theorem right_eval {D B : Type*} [Fintype D] (b : D → ℤ)
    (M : Matrix B (Fin 3 × D) ℤ) (i : B) (j : Fin 3) :
    (M * (rows b)ᵀ) i j = ∑ v, M i (j,v) * b v := by
  classical
  simp [rows, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    mul_ite, Finset.sum_ite_irrel]

def coeff {D : Type*} [Fintype D] (a b : D → ℤ) (V : Matrix D D ℤ) : ℤ :=
  ∑ v, (∑ u, a u * V u v) * b v

theorem atomic {D : Type*} [Fintype D] (a b : D → ℤ) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (B : Matrix D D ℤ) :
    rows a * (A ⊗ₖ B) * (rows b)ᵀ = coeff a b B • A := by
  classical
  ext i j
  simp only [right_eval, left_eval, Matrix.kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Genuine integral one-factor slice membership survives contraction even
for arbitrary coupled middle coefficients and arbitrary two independent tails. -/
theorem contracted_slice {D J : Type*} [Fintype D] [Fintype J]
    (a b : D → ℤ) (W : Fin 6 → Matrix (Fin 3) (Fin 3) ℤ) (S : J → Matrix D D ℤ)
    (c : Fin 6 × J → ℤ) :
    rows a * (∑ t : Fin 6 × J, c t • (W t.1 ⊗ₖ S t.2)) * (rows b)ᵀ =
      ∑ e : Fin 6, (∑ t : J, c (e,t)*coeff a b (S t)) • W e := by
  classical
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul,atomic,smul_smul]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_smul]

/-- Direct projected outer identity from a genuine slice restriction.
The annihilator property is stated as the corresponding recovery of each row
from its split projection; it is not assumed that the raw slice has rank one. -/
theorem projected {I O : Type*} [Fintype I] [Fintype O] [DecidableEq O]
    (X Z : Matrix O I ℤ) (U V : Matrix I O ℤ)
    (Ca Cb : Matrix (Fin 3) I ℤ) (M : Matrix I I ℤ) (o : O)
    (hM : X*M*Zᵀ=Matrix.stdBasisMatrix o o (1:ℤ))
    (ha : (Ca*U)*X=Ca) (hb : (Cb*V)*Z=Cb) (i j : Fin 3) :
    (Ca*M*Cbᵀ) i j = (Ca*U) i o * (Cb*V) j o := by
  have H : Ca*M*Cbᵀ = (Ca*U)*(Matrix.stdBasisMatrix o o (1:ℤ))*(Cb*V)ᵀ := by
    rw [←hM]
    calc
      _ = ((Ca*U)*X) * M * (((Cb*V)*Z)ᵀ) := by rw [ha,hb]
      _ = _ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [H]
  have diag_entry (A B : Matrix (Fin 3) O ℤ) :
      (A * Matrix.stdBasisMatrix o o (1:ℤ) * Bᵀ) i j = A i o * B j o := by
    have onecol (t : O) : (A * Matrix.stdBasisMatrix o o (1:ℤ)) i t =
        if t = o then A i o else 0 := by
      by_cases ht : t = o
      · subst t
        simp [Matrix.mul_apply,Matrix.stdBasisMatrix, mul_ite, Finset.sum_ite_irrel]
      · simp [Matrix.mul_apply,Matrix.stdBasisMatrix,ht,Ne.symm ht]
    rw [Matrix.mul_apply]
    simp [onecol, Matrix.transpose_apply,ite_mul]
  exact diag_entry (Ca*U) (Cb*V)

#print axioms left_eval
#print axioms right_eval
#print axioms atomic
#print axioms contracted_slice
#print axioms projected
end TomovR9.Contract
