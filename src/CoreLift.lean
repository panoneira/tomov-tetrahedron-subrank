import Lean
namespace TomovR9
abbrev WVec (n : Nat) := Fin n → Int

/-- Actual coordinatewise equality of reductions of kernels: if all output
coordinates of an integral lift are multiples of p, it can be corrected by a
p-multiple into the exact integral kernel. X comes with an integral section,
as produced by the genuine slice restriction in R8.
No assumption that p is prime is necessary for this identity. -/
theorem integralKernelLift {n m : Nat} (p : Int)
    (X : WVec n → WVec m) (U : WVec m → WVec n)
    (mapDiff : ∀ v w i, X (fun j => v j - p * w j) i = X v i - p * X w i)
    (sectionX : ∀ b, X (U b) = b)
    (v : WVec n) (h : ∀ i, p ∣ X v i) :
    ∃ z : WVec n, (∀ i, X z i = 0) ∧ ∀ j, p ∣ (v j-z j) := by
  let q : WVec m := fun i => Classical.choose (h i)
  have hq (i : Fin m) : X v i = p * q i := Classical.choose_spec (h i)
  refine ⟨fun j => v j-p*(U q j), ?_, ?_⟩
  · intro i
    rw [mapDiff, sectionX, hq]
    simp
  · intro j
    refine ⟨U q j, ?_⟩
    change v j - (v j - p * U q j) = p * U q j
    omega

/-- The reverse inclusion uses only compatibility of X with integral subtraction
of p multiples. Together with integralKernelLift this gives the two directions,
including the dimension-zero boundary cases. -/
theorem integralKernelReductionIff {n m : Nat} (p : Int)
    (X : WVec n → WVec m) (U : WVec m → WVec n)
    (mapDiff : ∀ v w i, X (fun j => v j - p * w j) i = X v i - p * X w i)
    (sectionX : ∀ b, X (U b) = b) (v : WVec n) :
    (∀ i, p ∣ X v i) ↔ ∃ z : WVec n, (∀ i, X z i = 0) ∧ ∀ j, p ∣ (v j-z j) := by
  constructor
  · exact integralKernelLift p X U mapDiff sectionX v
  · rintro ⟨z,hz,heq⟩ i
    let t : WVec n := fun j => Classical.choose (heq j)
    have h (j : Fin n) : v j-z j = p*t j := Classical.choose_spec (heq j)
    have hz' : z = fun j => v j-p*t j := funext (fun j => by have := h j; omega)
    have h0 := hz i
    rw [hz',mapDiff] at h0
    refine ⟨X t i, ?_⟩
    omega

#print axioms integralKernelLift
#print axioms integralKernelReductionIff
end TomovR9
