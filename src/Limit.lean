import AllPowers
import Mathlib.Data.Nat.Lattice
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Order.LiminfLimsup
namespace TomovR9
open scoped Topology
open Filter ATG.Slices ATG.TetrahedronR8

/-- Maximum size of a unit diagonal obtainable by three integer maps from
Tomov's actual tensor power. -/
noncomputable def integralSubrank (n : ℕ) : ℕ :=
  sSup {m : ℕ | RestrictsDiagonal (O := Fin m) (power W4 n)}

theorem attains_subrank (n : ℕ) :
    RestrictsDiagonal (O := Fin (integralSubrank n)) (power W4 n) := by
  change sSup {m : ℕ | RestrictsDiagonal (O:=Fin m) (power W4 n)} ∈
    {m : ℕ | RestrictsDiagonal (O:=Fin m) (power W4 n)}
  apply Nat.sSup_mem
  · refine ⟨0,0,0,0,?_⟩
    intro j
    exact Fin.elim0 j
  · refine ⟨4^n,?_⟩
    intro m hm
    have hb := power_diagonal_card_bound W4 n hm
    simpa only [Fintype.card_fin] using hb

theorem tomov_subrank_gap (n : ℕ) (hn : 0<n) :
    integralSubrank n ≤ 3^n-((3^n+48)/49) ∧ 49*integralSubrank n ≤ 48*3^n :=
  tomov_all_positive_powers n _ hn (attains_subrank n)

theorem relative_gap (n : ℕ) (hn : 0<n) :
    (integralSubrank n : ℝ)/(3:ℝ)^n ≤ 48/49 := by
  have hN := (tomov_subrank_gap n hn).2
  have hr : (49:ℝ) * (integralSubrank n : ℝ) ≤ (48:ℝ) * (3:ℝ)^n := by
    exact_mod_cast hN
  have hp : 0 < (3:ℝ)^n := pow_pos (by norm_num) _
  rw [div_le_div_iff₀ hp (by norm_num : 0 < (49:ℝ))]
  linarith

/-- The limsup bound in the printed theorem. This does not assume convergence. -/
theorem tomov_limsup_gap :
    Filter.limsup (fun n : ℕ => (integralSubrank n : ℝ)/(3:ℝ)^n) atTop ≤ 48/49 := by
  apply Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le (x := (0:ℝ)) atTop (fun n : ℕ => by positivity))
  exact (eventually_gt_atTop (0:ℕ)).mono (fun n hn => relative_gap n hn)

/-- Literal negation of the convergence-to-one in §9.3. This does not assert
existence or identify the optimal value of a limiting relative density. -/
theorem tomov_not_tendsto_one :
    ¬ Tendsto (fun n : ℕ => (integralSubrank n : ℝ)/(3:ℝ)^n) atTop (𝓝 1) := by
  intro h
  have hev : ∀ᶠ n : ℕ in atTop, (integralSubrank n : ℝ)/(3:ℝ)^n ≤ 48/49 :=
    (eventually_gt_atTop (0:ℕ)).mono (fun n hn => relative_gap n hn)
  have hx : (1:ℝ) ≤ 48/49 := le_of_tendsto h hev
  norm_num at hx

#print axioms attains_subrank
#print axioms tomov_subrank_gap
#print axioms relative_gap
#print axioms tomov_limsup_gap
#print axioms tomov_not_tendsto_one
end TomovR9
