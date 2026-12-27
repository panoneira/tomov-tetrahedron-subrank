import Basis
import Contraction
namespace TomovR9
open scoped Matrix Kronecker BigOperators
open Contract

theorem rows_vec {D : ℕ} (a : Fin D → ℤ) (v : Fin 3 × Fin D → ℤ) (i : Fin 3) :
    ((rows a) *ᵥ v) i = ∑ j, a j*v (i,j) := by
  classical
  simp [rows, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel]

/-- Rows killing the genuine outer integer kernel factor through its split projection. -/
theorem row_recovers {D m : ℕ} (X : Matrix (Fin m) (Fin 3 × Fin D) ℤ)
    (U : Matrix (Fin 3 × Fin D) (Fin m) ℤ) (h : X*U=1) (a : Fin D → ℤ)
    (van : LinearMap.ker X.mulVecLin ≤ LinearMap.ker (rows a).mulVecLin) :
    (rows a * U) * X = rows a := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hv : v-U *ᵥ (X *ᵥ v) ∈ LinearMap.ker X.mulVecLin := by
    change X *ᵥ (v-U *ᵥ (X *ᵥ v)) = 0
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,h,Matrix.one_mulVec,sub_self]
  have eq := van hv
  change rows a *ᵥ (v-U *ᵥ (X *ᵥ v)) = 0 at eq
  rw [Matrix.mulVec_sub, sub_eq_zero] at eq
  change ((rows a * U) * X) *ᵥ v = rows a *ᵥ v
  simpa only [Matrix.mulVec_mulVec,Matrix.mul_assoc] using eq.symm

/-- Produce the entire row frame directly from an arbitrary integral split
outer map. Coordinates of the integer kernel supply the 3k tail equations. -/
theorem outer_frame {D m : ℕ} (X : Matrix (Fin m) (Fin 3 × Fin D) ℤ)
    (U : Matrix (Fin 3 × Fin D) (Fin m) ℤ) (h : X*U=1) :
    ∃ (a : ℕ) (P : Matrix (Fin a) (Fin D) ℤ) (E : Matrix (Fin D) (Fin a) ℤ),
      D ≤ a+3*(3*D-m) ∧ P*E=1 ∧ ∀ s, (rows (P s)*U)*X=rows (P s) := by
  classical
  let K := LinearMap.ker X.mulVecLin
  let k := Module.finrank ℤ K
  have hmk := outer_ker_size X U h
  change Fintype.card (Fin m) + k = Fintype.card (Fin 3 × Fin D) at hmk
  simp only [Fintype.card_fin, Fintype.card_prod] at hmk
  have hk : k=3*D-m := by omega
  let B := Module.finBasis ℤ K
  let b : Fin k → Fin 3 → Fin D → ℤ := fun l i j => (B l).1 (i,j)
  obtain ⟨a,P,E,hd,he,hm⟩ := tail_frame b
  refine ⟨a,P,E,by simpa [hk] using hd,he,?_⟩
  intro s
  apply row_recovers X U h
  have hb (l : Fin k) : (rows (P s)).mulVecLin ((B l).1) = 0 := by
    funext i
    change (rows (P s) *ᵥ (B l).1) i = 0
    rw [rows_vec]
    have hz : eqMap b (P s) = 0 := hm s
    have heq := congrFun hz (i,l)
    simpa only [eqMap_apply, b, mul_comm, Pi.zero_apply] using heq
  have hv : (rows (P s)).mulVecLin.comp K.subtype = 0 := by
    apply B.ext
    intro l
    exact hb l
  intro v hv'
  exact LinearMap.congr_fun hv ⟨v,hv'⟩

#print axioms rows_vec
#print axioms row_recovers
#print axioms outer_frame
end TomovR9
