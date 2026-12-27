import VerifiedCore
namespace TomovR9
open ATG.TetrahedronR8
/-- Vertex and complementary face indices in (7.1), respectively, in
the order 01,02,03,12,13,23; signed coefficients combine orientation
with the opposite-edge weights in (7.3). -/
def srcIJ : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def faceKL : Fin 6 → Fin 4 × Fin 4 := ![(2,3),(1,3),(1,2),(0,3),(0,2),(0,1)]
def signedWeight : Fin 6 → ℤ := ![2,-3,5,5,-3,2]
def difference (v : Fin 4 × Fin 4) (i : Fin 4) : ℤ :=
  (if i=v.1 then 1 else 0) - (if i=v.2 then 1 else 0)
theorem W4_source_formula : ∀ e i j,
    W4 e i j = signedWeight e * difference (srcIJ e) i * difference (faceKL e) j := by
  decide

#print axioms W4_source_formula
end TomovR9
