import RestrictionProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
Integral slice restrictions, reindexing, and actual grouped powers.
R1 supplies RestrictsDiagonal and restriction_grouped. No theorem about
the research constructions is postulated here.
-/
namespace ATG.Slices
open scoped Matrix Kronecker BigOperators

def relabel {I I' M M' : Type*} (e : I' ≃ I) (f : M' ≃ M)
    (T : M → Matrix I I ℤ) : M' → Matrix I' I' ℤ :=
  fun t => (T (f t)).submatrix e e

theorem contraction_relabel {I I' M M' O O' : Type*}
    [Fintype M] [Fintype M'] (e : I' ≃ I) (f : M' ≃ M) (g : O' ≃ O)
    (T : M → Matrix I I ℤ) (C : Matrix O M ℤ) (i : O') :
    contraction (relabel e f T) (C.submatrix g f) i =
      (contraction T C (g i)).submatrix e e := by
  ext a b
  simp only [contraction, relabel, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact f.sum_comp (fun t => C (g i) t * T t (e a) (e b))

/-- True restrictions are invariant in the forward direction under relabeling
all three tensor indices and the diagonal labels. -/
theorem restriction_relabel {I I' M M' O O' : Type*}
    [Fintype I] [Fintype I'] [Fintype M] [Fintype M']
    [DecidableEq O] [DecidableEq O']
    (e : I' ≃ I) (f : M' ≃ M) (g : O' ≃ O)
    {T : M → Matrix I I ℤ}
    (h : RestrictsDiagonal (O := O) T) :
    RestrictsDiagonal (O := O') (relabel e f T) := by
  obtain ⟨L,R,C,h⟩ := h
  refine ⟨L.submatrix g e, R.submatrix g e, C.submatrix g f, ?_⟩
  intro i
  rw [contraction_relabel, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]
  ext a b
  simp [Matrix.submatrix_apply, Matrix.stdBasisMatrix, g.injective.eq_iff]

theorem restriction_relabel_iff {I I' M M' O O' : Type*}
    [Fintype I] [Fintype I'] [Fintype M] [Fintype M']
    [DecidableEq O] [DecidableEq O']
    (e : I' ≃ I) (f : M' ≃ M) (g : O' ≃ O)
    (T : M → Matrix I I ℤ) :
    RestrictsDiagonal (O := O') (relabel e f T) ↔ RestrictsDiagonal (O := O) T := by
  constructor
  · intro h
    have h' := restriction_relabel e.symm f.symm g.symm h
    have hr : relabel e.symm f.symm (relabel e f T) = T := by
      funext t
      ext a b
      simp [relabel, Matrix.submatrix_apply]
    rwa [hr] at h'
  · exact restriction_relabel e f g

abbrev Word (A : Type*) (n : ℕ) := Fin n → A

/-- Each entry of the actual n-fold grouped tensor power, with finite-word labels. -/
def power {I M : Type*} (T : M → Matrix I I ℤ) (n : ℕ) :
    Word M n → Matrix (Word I n) (Word I n) ℤ :=
  fun t a b => ∏ j : Fin n, T (t j) (a j) (b j)

def splitWord (A : Type*) (m n : ℕ) :
    Word A (m+n) ≃ Word A m × Word A n :=
  (Equiv.arrowCongr (@finSumFinEquiv m n).symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) A)

@[simp] theorem splitWord_fst {A : Type*} (m n : ℕ) (w : Word A (m+n)) (i : Fin m) :
    (splitWord A m n w).1 i = w (Fin.castAdd n i) := rfl

@[simp] theorem splitWord_snd {A : Type*} (m n : ℕ) (w : Word A (m+n)) (i : Fin n) :
    (splitWord A m n w).2 i = w (Fin.natAdd m i) := rfl

/-- The mathematical power is the product of two powers after a true reindexing. -/
theorem power_add {I M : Type*} (T : M → Matrix I I ℤ) (m n : ℕ) :
    power T (m+n) =
      relabel (splitWord I m n) (splitWord M m n) (grouped (power T m) (power T n)) := by
  funext t
  ext a b
  simp only [power, relabel, grouped, Matrix.submatrix_apply, Matrix.kronecker_apply,
    splitWord_fst, splitWord_snd]
  exact Fin.prod_univ_add _

/-- Restriction to a diagonal with a label for every outer word, at degree n. -/
def FullPower {I M : Type*} [Fintype I] [Fintype M] [DecidableEq I]
    (T : M → Matrix I I ℤ) (n : ℕ) : Prop :=
  RestrictsDiagonal (O := Word I n) (power T n)

/-- This is not an abstract closure hypothesis: it is the actual integral-slice
restriction predicate on genuine finite-word tensor powers. -/
theorem fullPower_add {I M : Type*} [Fintype I] [Fintype M] [DecidableEq I]
    (T : M → Matrix I I ℤ) (m n : ℕ)
    (hm : FullPower T m) (hn : FullPower T n) : FullPower T (m+n) := by
  unfold FullPower at *
  rw [power_add]
  exact restriction_relabel (splitWord I m n) (splitWord M m n)
    (splitWord I m n) (restriction_grouped hm hn)

theorem word_card {I : Type*} [Fintype I] (n : ℕ) :
    Fintype.card (Word I n) = Fintype.card I ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- A true integral slice restriction cannot exceed the dimension of the outer
mode. The argument sums the actual slice identities, reduces the resulting
split surjection modulo 2, and compares the two finite function-space sizes. -/
theorem diagonal_card_bound {I M O : Type*} [Fintype I] [Fintype M]
    [Fintype O] [DecidableEq O] {T : M → Matrix I I ℤ}
    (h : RestrictsDiagonal (O := O) T) :
    Fintype.card O ≤ Fintype.card I := by
  classical
  obtain ⟨L,R,C,h⟩ := h
  have hdiag : (∑ i : O, Matrix.stdBasisMatrix i i (1 : ℤ)) = 1 := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply, Matrix.stdBasisMatrix, Matrix.one_apply]
    · simp [Matrix.sum_apply, Matrix.stdBasisMatrix, Matrix.one_apply, hab,
        show ∀ i : O, ¬ (i = a ∧ i = b) from
          fun i hh => hab (hh.1.symm.trans hh.2)]
  have hsum : L * (∑ i : O, contraction T C i) * Rᵀ = 1 := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    simpa only [h] using hdiag
  let B0 : Matrix I O ℤ := (∑ i : O, contraction T C i) * Rᵀ
  have hB0 : L * B0 = 1 := by
    simpa only [B0, ← Matrix.mul_assoc] using hsum
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let A : Matrix O I (ZMod 2) := L.map f
  let B : Matrix I O (ZMod 2) := B0.map f
  have hAB : A * B = 1 := by
    change L.map f * B0.map f = 1
    rw [← Matrix.map_mul, hB0, Matrix.map_one f (map_zero f) (map_one f)]
  have hs : Function.Surjective (fun v : I → ZMod 2 => A *ᵥ v) := by
    intro v
    refine ⟨B *ᵥ v, ?_⟩
    change A *ᵥ (B *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hc := Fintype.card_le_of_surjective _ hs
  have hp : (2 : ℕ) ^ Fintype.card O ≤ 2 ^ Fintype.card I := by
    simpa only [Fintype.card_fun, ZMod.card] using hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp

theorem power_diagonal_card_bound {I M O : Type*} [Fintype I] [Fintype M]
    [Fintype O] [DecidableEq O] (T : M → Matrix I I ℤ) (n : ℕ)
    (h : RestrictsDiagonal (O := O) (power T n)) :
    Fintype.card O ≤ Fintype.card I ^ n := by
  simpa only [word_card] using diagonal_card_bound h


end ATG.Slices
