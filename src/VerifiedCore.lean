import RestrictionProduct
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ATG.TetrahedronR8
open scoped Matrix BigOperators
set_option maxHeartbeats 3000000

def W4 : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
 ![!![0,0,2,-2;0,0,-2,2;0,0,0,0;0,0,0,0],
   !![0,-3,0,3;0,0,0,0;0,3,0,-3;0,0,0,0],
   !![0,5,-5,0;0,0,0,0;0,0,0,0;0,-5,5,0],
   !![0,0,0,0;5,0,0,-5;-5,0,0,5;0,0,0,0],
   !![0,0,0,0;-3,0,3,0;0,0,0,0;3,0,-3,0],
   !![0,0,0,0;0,0,0,0;2,-2,0,0;-2,2,0,0]]

def W3 : Fin 6 → Matrix (Fin 3) (Fin 3) ℤ :=
  fun k => (W4 k).submatrix Fin.castSucc Fin.castSucc

def zext (v : Fin 3 → ℤ) : Fin 4 → ℤ := ![v 0,v 1,v 2,-(v 0+v 1+v 2)]

theorem zext_sum (v : Fin 3 → ℤ) : ∑ i : Fin 4, zext v i = 0 := by
  simp [Fin.sum_univ_succ, zext]

theorem weighted_outer_prime_coverage4 (x y : Fin 4 → ℤ) (c : Fin 6 → ℤ)
    (hx : ∑ i : Fin 4, x i = 0) (hy : ∑ i : Fin 4, y i = 0)
    (h : ∀ i j, x i * y j = ∑ k : Fin 6, c k * W4 k i j) :
    (∀ i j, (2 : ℤ) ∣ x i * y j) ∨
    (∀ i j, (3 : ℤ) ∣ x i * y j) ∨
    (∀ i j, (5 : ℤ) ∣ x i * y j) := by
  simp [Fin.sum_univ_succ] at hx hy
  have hd0 : x 0 * y 0 = 0 := by simpa [W4, Fin.sum_univ_succ] using h 0 0
  have hd1 : x 1 * y 1 = 0 := by simpa [W4, Fin.sum_univ_succ] using h 1 1
  have hd2 : x 2 * y 2 = 0 := by simpa [W4, Fin.sum_univ_succ] using h 2 2
  have hd3 : x 3 * y 3 = 0 := by simpa [W4, Fin.sum_univ_succ] using h 3 3
  rcases mul_eq_zero.mp hd0 with hx0 | hy0 <;>
    rcases mul_eq_zero.mp hd1 with hx1 | hy1 <;>
    rcases mul_eq_zero.mp hd2 with hx2 | hy2 <;>
    rcases mul_eq_zero.mp hd3 with hx3 | hy3
  · left
    intro i j
    fin_cases i <;> simp [hx0,hx1,hx2,hx3]
  · left
    have hx3 : x 3 = 0 := by omega
    intro i j
    fin_cases i <;> simp [hx0,hx1,hx2,hx3]
  · left
    have hx2 : x 2 = 0 := by omega
    intro i j
    fin_cases i <;> simp [hx0,hx1,hx2,hx3]
  · have hxpair : x 3 = -(x 2) := by omega
    have hypair : y 1 = -(y 0) := by omega
    have htarget := h 2 0
    have hother1 := h 1 3
    have hother2 := h 3 3
    simp [W4, Fin.sum_univ_succ, hx0, hx1, hy2, hy3] at htarget hother1 hother2
    have hdiv : (2 : ℤ) ∣ x 2 * y 0 := by omega
    left
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxpair,hypair, hx0, hx1, hy2, hy3, neg_mul, mul_neg, hdiv]
  · left
    have hx1 : x 1 = 0 := by omega
    intro i j
    fin_cases i <;> simp [hx0,hx1,hx2,hx3]
  · have hxpair : x 3 = -(x 1) := by omega
    have hypair : y 2 = -(y 0) := by omega
    have htarget := h 1 0
    have hother1 := h 2 3
    have hother2 := h 3 3
    simp [W4, Fin.sum_univ_succ, hx0, hx2, hy1, hy3] at htarget hother1 hother2
    have hdiv : (3 : ℤ) ∣ x 1 * y 0 := by omega
    right; left
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxpair,hypair, hx0, hx2, hy1, hy3, neg_mul, mul_neg, hdiv]
  · have hxpair : x 2 = -(x 1) := by omega
    have hypair : y 3 = -(y 0) := by omega
    have htarget := h 1 0
    have hother1 := h 3 2
    have hother2 := h 3 3
    simp [W4, Fin.sum_univ_succ, hx0, hx3, hy1, hy2] at htarget hother1 hother2
    have hdiv : (5 : ℤ) ∣ x 1 * y 0 := by omega
    right; right
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxpair,hypair, hx0, hx3, hy1, hy2, neg_mul, mul_neg, hdiv]
  · left
    have hy0 : y 0 = 0 := by omega
    intro i j
    fin_cases j <;> simp [hy0,hy1,hy2,hy3]
  · left
    have hx0 : x 0 = 0 := by omega
    intro i j
    fin_cases i <;> simp [hx0,hx1,hx2,hx3]
  · have hxpair : x 3 = -(x 0) := by omega
    have hypair : y 2 = -(y 1) := by omega
    have htarget := h 0 1
    have hother1 := h 2 3
    have hother2 := h 3 3
    simp [W4, Fin.sum_univ_succ, hx1, hx2, hy0, hy3] at htarget hother1 hother2
    have hdiv : (5 : ℤ) ∣ x 0 * y 1 := by omega
    right; right
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxpair,hypair, hx1, hx2, hy0, hy3, neg_mul, mul_neg, hdiv]
  · have hxpair : x 2 = -(x 0) := by omega
    have hypair : y 3 = -(y 1) := by omega
    have htarget := h 0 1
    have hother1 := h 3 2
    have hother2 := h 3 3
    simp [W4, Fin.sum_univ_succ, hx1, hx3, hy0, hy2] at htarget hother1 hother2
    have hdiv : (3 : ℤ) ∣ x 0 * y 1 := by omega
    right; left
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxpair,hypair, hx1, hx3, hy0, hy2, neg_mul, mul_neg, hdiv]
  · left
    have hy1 : y 1 = 0 := by omega
    intro i j
    fin_cases j <;> simp [hy0,hy1,hy2,hy3]
  · have hxpair : x 1 = -(x 0) := by omega
    have hypair : y 3 = -(y 2) := by omega
    have htarget := h 0 2
    have hother1 := h 3 1
    have hother2 := h 3 3
    simp [W4, Fin.sum_univ_succ, hx2, hx3, hy0, hy1] at htarget hother1 hother2
    have hdiv : (2 : ℤ) ∣ x 0 * y 2 := by omega
    left
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxpair,hypair, hx2, hx3, hy0, hy1, neg_mul, mul_neg, hdiv]
  · left
    have hy2 : y 2 = 0 := by omega
    intro i j
    fin_cases j <;> simp [hy0,hy1,hy2,hy3]
  · left
    have hy3 : y 3 = 0 := by omega
    intro i j
    fin_cases j <;> simp [hy0,hy1,hy2,hy3]
  · left
    intro i j
    fin_cases j <;> simp [hy0,hy1,hy2,hy3]

#print axioms zext_sum
#print axioms weighted_outer_prime_coverage4
/-- Every integral outer product in the compressed weighted slice lattice is
in one of the three prime sublattices. No finite enumeration of coefficients. -/
theorem weighted_outer_prime_coverage3 (x y : Fin 3 → ℤ) (c : Fin 6 → ℤ)
    (h : ∀ i j, x i * y j = ∑ k : Fin 6, c k * W3 k i j) :
    (∀ i j, (2 : ℤ) ∣ x i * y j) ∨
    (∀ i j, (3 : ℤ) ∣ x i * y j) ∨
    (∀ i j, (5 : ℤ) ∣ x i * y j) := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h10 := h 1 0
  have h11 := h 1 1
  have h12 := h 1 2
  have h20 := h 2 0
  have h21 := h 2 1
  have h22 := h 2 2
  simp [W3, W4, Fin.sum_univ_succ] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  have h00' : x 0 * y 0 = 0 := mul_eq_zero.mpr h00
  have h11' : x 1 * y 1 = 0 := mul_eq_zero.mpr h11
  have h22' : x 2 * y 2 = 0 := mul_eq_zero.mpr h22
  have hh : ∀ i j, zext x i * zext y j = ∑ k : Fin 6, c k * W4 k i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [zext,W4,Fin.sum_univ_succ] <;>
      first | assumption | (apply mul_eq_zero.mp; nlinarith only [h00',h01,h02,h10,h11',h12,h20,h21,h22']) | nlinarith only [h00',h01,h02,h10,h11',h12,h20,h21,h22']
  rcases weighted_outer_prime_coverage4 (zext x) (zext y) c (zext_sum x) (zext_sum y) hh with h2 | h3 | h5
  · left
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact h2 0 0 | exact h2 0 1 | exact h2 0 2 | exact h2 1 0 | exact h2 1 1 | exact h2 1 2 | exact h2 2 0 | exact h2 2 1 | exact h2 2 2
  · right; left
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact h3 0 0 | exact h3 0 1 | exact h3 0 2 | exact h3 1 0 | exact h3 1 1 | exact h3 1 2 | exact h3 2 0 | exact h3 2 1 | exact h3 2 2
  · right; right
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact h5 0 0 | exact h5 0 1 | exact h5 0 2 | exact h5 1 0 | exact h5 1 1 | exact h5 1 2 | exact h5 2 0 | exact h5 2 1 | exact h5 2 2
#print axioms weighted_outer_prime_coverage3

end ATG.TetrahedronR8
namespace ATG.R8Count
theorem six_cover {O : Type*} [Fintype O] (k : ℕ)
    (A B C D E F : Finset O) [DecidableEq O]
    (h : (Finset.univ : Finset O) ⊆ A ∪ B ∪ C ∪ D ∪ E ∪ F)
    (ha : A.card ≤ 8*k) (hb : B.card ≤ 8*k) (hc : C.card ≤ 8*k)
    (hd : D.card ≤ 8*k) (he : E.card ≤ 8*k) (hf : F.card ≤ 8*k) :
    Fintype.card O ≤ 48*k := by
  have h0 := Finset.card_le_card h
  rw [Finset.card_univ] at h0
  have h1 := Finset.card_union_le A B
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le (A ∪ B ∪ C) D
  have h4 := Finset.card_union_le (A ∪ B ∪ C ∪ D) E
  have h5 := Finset.card_union_le (A ∪ B ∪ C ∪ D ∪ E) F
  omega
theorem exact_gap (N m k : ℕ) (hn : m + k = N) (hm : m ≤ 48*k) :
    m ≤ N - ((N+48)/49) ∧ 49*m ≤ 48*N := by omega
#print axioms six_cover
#print axioms exact_gap
end ATG.R8Count
