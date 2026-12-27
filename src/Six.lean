import Contraction
import SidesFromW
namespace TomovR9
open scoped Matrix Kronecker BigOperators
open Contract

def Sources {D m : ℕ} (X : Matrix (Fin m) (Fin 3 × Fin D) ℤ)
    (U : Matrix (Fin 3 × Fin D) (Fin m) ℤ) (o : Fin m) (v : V) : Prop :=
    ∃ a : Fin D → ℤ, (rows a*U)*X=rows a ∧
      ∀ i, v i = (rows a*U) i o

theorem sources_closed {D m : ℕ} (X : Matrix (Fin m) (Fin 3 × Fin D) ℤ)
    (U : Matrix (Fin 3 × Fin D) (Fin m) ℤ) (o : Fin m) (x y z : V)
    (hx : Sources X U o x) (hy : Sources X U o y) (hz : Sources X U o z) :
    Sources X U o (mix x y z) := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  obtain ⟨c,hc,ec⟩ := hz
  let d : Fin D→ℤ := fun j => 15*a j + 10*b j + 6*c j
  have hd : rows d = (15:ℤ) • rows a + (10:ℤ) • rows b + (6:ℤ) • rows c := by
    ext i j
    by_cases h : j.1=i <;> simp [rows,d,h, Matrix.add_apply, Matrix.smul_apply]
  refine ⟨d,?_,?_⟩
  · simp only [hd,Matrix.add_mul,Matrix.smul_mul,ha,hb,hc]
  · intro i
    simp [mix,ea,eb,ec,hd,Matrix.add_mul,Matrix.smul_mul,Matrix.add_apply,Matrix.smul_apply]

theorem original_slice_six {D m : ℕ} {J : Type*} [Fintype J]
    (S : J → Matrix (Fin D) (Fin D) ℤ)
    (X Z : Matrix (Fin m) (Fin 3 × Fin D) ℤ)
    (U V : Matrix (Fin 3 × Fin D) (Fin m) ℤ) (o : Fin m) (c : Fin 6 × J → ℤ)
    (h : X*(∑ t : Fin 6 × J, c t • (ATG.TetrahedronR8.W3 t.1 ⊗ₖ S t.2))*Zᵀ =
       Matrix.stdBasisMatrix o o (1:ℤ)) :
    Side 2 (Sources X U o) ∨ Side 2 (Sources Z V o) ∨
    Side 3 (Sources X U o) ∨ Side 3 (Sources Z V o) ∨
    Side 5 (Sources X U o) ∨ Side 5 (Sources Z V o) := by
  apply six_sides_from_W3 _ _ (sources_closed X U o) (sources_closed Z V o)
  intro x hx y hy
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  refine ⟨fun e => ∑ t : J, c (e,t)*coeff a b (S t),?_⟩
  intro i j
  have hp := projected X Z U V (rows a) (rows b) _ o h ha hb i j
  have hi := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i j)
    (contracted_slice a b ATG.TetrahedronR8.W3 S c)
  simpa only [ea,eb,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hp.symm.trans hi

#print axioms sources_closed
#print axioms original_slice_six
end TomovR9
