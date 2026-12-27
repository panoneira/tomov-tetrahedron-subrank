import CoreCRT
import VerifiedCore
namespace TomovR9
/-- Inputs are actual W3 slice coefficients, not a prime-cover oracle.
The hypothesis on L and R is precisely the integer one-factor membership
whose mathematical derivation is displayed in the note. -/
theorem six_sides_from_W3 (L R : V → Prop)
    (hL : ∀ x y z, L x → L y → L z → L (mix x y z))
    (hR : ∀ x y z, R x → R y → R z → R (mix x y z))
    (hc : ∀ x, L x → ∀ y, R y → ∃ c : Fin 6 → ℤ,
        ∀ i j, x i * y j = ∑ b, c b * ATG.TetrahedronR8.W3 b i j) :
    Side 2 L ∨ Side 2 R ∨ Side 3 L ∨ Side 3 R ∨ Side 5 L ∨ Side 5 R := by
  apply six_sides L R hL hR
  intro x hx y hy
  obtain ⟨c,heq⟩ := hc x hx y hy
  exact ATG.TetrahedronR8.weighted_outer_prime_coverage3 x y c heq

#print axioms six_sides_from_W3
end TomovR9
