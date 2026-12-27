import PowerClosure
import VerifiedCore
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace TomovR9
open scoped Matrix Kronecker BigOperators
open ATG.Slices ATG.TetrahedronR8

def insert : Matrix (Fin 4) (Fin 3) ℤ := !![1,0,0;0,1,0;0,0,1;-1,-1,-1]

theorem insert_slice (t : Fin 6) : insert * W3 t * insertᵀ = W4 t := by
  have h : ∀ t : Fin 6, ∀ i j, (insert * W3 t * insertᵀ) i j = W4 t i j := by decide
  ext i j
  exact h t i j

def along {I J : Type*} {n : ℕ} (A : Fin n → Matrix I J ℤ) :
    Matrix (Word I n) (Word J n) ℤ :=
  fun a b => ∏ i, A i (a i) (b i)

theorem along_mul {I J K : Type*} [Fintype J] {n : ℕ}
    (A : Fin n → Matrix I J ℤ) (B : Fin n → Matrix J K ℤ) :
    along A * along B = along (fun i => A i * B i) := by
  classical
  ext a b
  simp only [along,Matrix.mul_apply,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i c => A i (a i) c * B i c (b i))).symm

theorem along_transpose {I J : Type*} {n : ℕ} (A : Fin n → Matrix I J ℤ) :
    (along A)ᵀ = along (fun i => (A i)ᵀ) := rfl

theorem insert_all_powers (n : ℕ) (t : Word (Fin 6) n) :
    let E := along (fun _ : Fin n => insert)
    E * power W3 n t * Eᵀ = power W4 n t := by
  dsimp only
  change along _ * along (fun i => W3 (t i)) * (along _)ᵀ = along (fun i => W4 (t i))
  rw [along_transpose,along_mul,along_mul]
  simp_rw [insert_slice]

/-- The rectangular coordinate compression is valid at every exponent for
genuine arbitrary integer restrictions of the original 4-by-6-by-4 model. -/
theorem restrict_compress (n m : ℕ)
    (h : RestrictsDiagonal (O := Fin m) (power W4 n)) :
    RestrictsDiagonal (O := Fin m) (power W3 n) := by
  classical
  obtain ⟨X,Z,C,h⟩ := h
  let E := along (fun _ : Fin n => insert)
  refine ⟨X*E,Z*E,C,?_⟩
  intro o
  have hf (t : Word (Fin 6) n) : E*power W3 n t*Eᵀ=power W4 n t :=
    insert_all_powers n t
  have hg : E * contraction (power W3 n) C o * Eᵀ = contraction (power W4 n) C o := by
    simp only [contraction,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,hf]
  have hh := h o
  rw [←hg] at hh
  simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using hh

#print axioms insert_slice
#print axioms along_mul
#print axioms along_transpose
#print axioms insert_all_powers
#print axioms restrict_compress
end TomovR9
