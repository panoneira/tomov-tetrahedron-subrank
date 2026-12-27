import GroupGap
import Embed
namespace TomovR9
open scoped Matrix Kronecker BigOperators
open ATG.Slices ATG.TetrahedronR8
set_option maxHeartbeats 1200000

theorem compressed_power {m : ℕ} (n : ℕ)
    (h : RestrictsDiagonal (O := Fin m) (power W3 (n+1))) :
    m ≤ 3^(n+1) - ((3^(n+1)+48)/49) ∧ 49*m ≤ 48*3^(n+1) := by
  classical
  let e := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).symm
  let f := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 6)).symm
  have he : power W3 (n+1) = relabel e f (grouped W3 (power W3 n)) := by
    funext t
    ext a b
    exact Fin.prod_univ_succ (fun i => W3 (t i) (a i) (b i))
  rw [he] at h
  have hh : RestrictsDiagonal (O := Fin m) (grouped W3 (power W3 n)) :=
    (restriction_relabel_iff e f (Equiv.refl (Fin m)) (grouped W3 (power W3 n))).mp h
  have card : Fintype.card (Word (Fin 3) n) = 3^n := by rw [word_card,Fintype.card_fin]
  let d : Fin (3^n) ≃ Word (Fin 3) n := (Fintype.equivFinOfCardEq card).symm
  let S : Word (Fin 6) n → Matrix (Fin (3^n)) (Fin (3^n)) ℤ :=
    fun t => (power W3 n t).submatrix d d
  let ep := (Equiv.refl (Fin 3)).prodCongr d
  let fp := Equiv.refl (Fin 6 × Word (Fin 6) n)
  have hh' := restriction_relabel ep fp (Equiv.refl (Fin m)) (T := grouped W3 (power W3 n)) hh
  have he' : relabel ep fp (grouped W3 (power W3 n)) = grouped W3 S := rfl
  rw [he'] at hh'
  have out := grouped_gap (m:=m) (D:=3^n) S hh'
  simpa only [pow_succ', Nat.mul_assoc] using out

/-- The main bound for the ORIGINAL four-coordinate, six-slice integer tensor,
all positive degrees, and every genuine integral restriction to a diagonal. -/
theorem tomov_all_positive_powers (n m : ℕ) (hn : 0<n)
    (h : RestrictsDiagonal (O := Fin m) (power W4 n)) :
    m ≤ 3^n - ((3^n+48)/49) ∧ 49*m ≤ 48*3^n := by
  cases n with
  | zero => omega
  | succ n => exact compressed_power n (restrict_compress _ _ h)

#print axioms compressed_power
#print axioms tomov_all_positive_powers
end TomovR9
