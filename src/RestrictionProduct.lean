import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Matrix.Notation

/-! Genuine integral slice restrictions are closed under grouped Kronecker products.
The output diagonal is the actual standard matrix unit for each output label.
This is the finite slice-map formulation, not a preexisting Mathlib subrank definition. -/
namespace ATG.Slices

open scoped Matrix Kronecker BigOperators

def contraction {I M O : Type*} [Fintype M]
    (T : M → Matrix I I ℤ) (C : Matrix O M ℤ) (i : O) : Matrix I I ℤ :=
  ∑ t : M, C i t • T t

/-- Existence of integer maps to the diagonal with labels O. -/
def RestrictsDiagonal {I M O : Type*} [Fintype I] [Fintype M] [DecidableEq O]
    (T : M → Matrix I I ℤ) : Prop :=
  ∃ (L R : Matrix O I ℤ) (C : Matrix O M ℤ), ∀ i : O,
    L * contraction T C i * Rᵀ = Matrix.stdBasisMatrix i i (1 : ℤ)

def grouped {I J M N : Type*} (T : M → Matrix I I ℤ) (S : N → Matrix J J ℤ) :
    M × N → Matrix (I × J) (I × J) ℤ :=
  fun p => T p.1 ⊗ₖ S p.2

theorem contraction_grouped {I J M N O P : Type*} [Fintype M] [Fintype N]
    (T : M → Matrix I I ℤ) (S : N → Matrix J J ℤ)
    (C : Matrix O M ℤ) (D : Matrix P N ℤ) (i : O) (j : P) :
    contraction (grouped T S) (C ⊗ₖ D) (i,j) =
      contraction T C i ⊗ₖ contraction S D j := by
  ext a b
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  simp only [contraction, grouped, Matrix.kronecker_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro s hs
  ac_rfl

theorem restriction_grouped {I J M N O P : Type*}
    [Fintype I] [Fintype J] [Fintype M] [Fintype N] [DecidableEq O] [DecidableEq P]
    {T : M → Matrix I I ℤ} {S : N → Matrix J J ℤ}
    (hT : RestrictsDiagonal (O := O) T) (hS : RestrictsDiagonal (O := P) S) :
    RestrictsDiagonal (O := O × P) (grouped T S) := by
  obtain ⟨L₁,R₁,C₁,h₁⟩ := hT
  obtain ⟨L₂,R₂,C₂,h₂⟩ := hS
  refine ⟨L₁ ⊗ₖ L₂, R₁ ⊗ₖ R₂, C₁ ⊗ₖ C₂, ?_⟩
  rintro ⟨i,j⟩
  rw [contraction_grouped, ← Matrix.mul_kronecker_mul]
  have ht : (R₁ ⊗ₖ R₂)ᵀ = R₁ᵀ ⊗ₖ R₂ᵀ := rfl
  rw [ht, ← Matrix.mul_kronecker_mul, h₁, h₂, Matrix.stdBasisMatrix_kronecker_stdBasisMatrix]
  simp

#print axioms contraction_grouped
#print axioms restriction_grouped

end ATG.Slices
