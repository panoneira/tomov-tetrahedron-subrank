import Frame
import Budget
import Six
import Split
namespace TomovR9
open scoped Matrix Kronecker BigOperators
open Contract

def blocks {a D : ℕ} (P : Matrix (Fin a) (Fin D) ℤ) :
    Matrix (Fin 3 × Fin a) (Fin 3 × Fin D) ℤ :=
  (1 : Matrix (Fin 3) (Fin 3) ℤ) ⊗ₖ P

theorem blocks_entry {a D : ℕ} (P : Matrix (Fin a) (Fin D) ℤ)
    (r : Fin 3 × Fin a) (q : Fin 3 × Fin D) : blocks P r q = rows (P r.2) r.1 q := by
  rcases r with ⟨i,s⟩
  rcases q with ⟨j,d⟩
  change ((1 : Matrix (Fin 3) (Fin 3) ℤ) i j) * P s d = if j=i then P s d else 0
  rw [Matrix.one_apply]
  by_cases h : i = j
  · simp only [if_pos h,if_pos h.symm,one_mul]
  · simp only [if_neg h,if_neg (Ne.symm h),zero_mul]

theorem blocks_apply {a D : ℕ} {O : Type*} (P : Matrix (Fin a) (Fin D) ℤ)
    (M : Matrix (Fin 3 × Fin D) O ℤ) (r : Fin 3 × Fin a) (o : O) :
    (blocks P*M) r o = (rows (P r.2)*M) r.1 o := by
  simp only [Matrix.mul_apply,blocks_entry]

noncomputable def bad {D m : ℕ} (X : Matrix (Fin m) (Fin 3 × Fin D) ℤ)
    (U : Matrix (Fin 3 × Fin D) (Fin m) ℤ) (p : ℤ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun o => Side p (Sources X U o))

theorem bad_iff {D m : ℕ} (X : Matrix (Fin m) (Fin 3 × Fin D) ℤ)
    (U : Matrix (Fin 3 × Fin D) (Fin m) ℤ) (p : ℤ) (o : Fin m) :
    o∈bad X U p ↔ Side p (Sources X U o) := by
  classical
  simp [bad]

theorem budget_eight {D m : ℕ} (X : Matrix (Fin m) (Fin 3 × Fin D) ℤ)
    (U : Matrix (Fin 3 × Fin D) (Fin m) ℤ) (h : X*U=1) (p : ℕ) [Fact p.Prime] :
    (bad X U (p:ℤ)).card ≤ 8*(3*D-m) := by
  classical
  obtain ⟨a,P,E,hd,he,hrow⟩ := outer_frame X U h
  have hblk : blocks P * blocks E = 1 := by
    unfold blocks
    rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,he,Matrix.one_kronecker_one]
  have hf : (blocks P*U)*X=blocks P := by
    ext r q
    calc
      _ = ((rows (P r.2)*U)*X) r.1 q := by
        simp only [Matrix.mul_apply,blocks_entry]
      _ = rows (P r.2) r.1 q := congrFun (congrFun (hrow r.2) r.1) q
      _ = _ := (blocks_entry _ _ _).symm
  have hz (o : Fin m) (ho : o ∈ bad X U (p:ℤ)) (r : Fin 3 × Fin a) :
      (p:ℤ) ∣ (blocks P*U) r o := by
    rw [blocks_apply]
    exact (bad_iff X U _ o).mp ho (fun i => (rows (P r.2)*U) i o)
      ⟨P r.2,hrow r.2,fun _ => rfl⟩ r.1
  have hb := split_mod_zero_columns p (blocks P*U) (X*blocks E)
    (support_section _ _ _ _ hf hblk) (bad X U (p:ℤ)) hz
  simp only [Fintype.card_prod,Fintype.card_fin] at hb
  have hmk := outer_ker_size X U h
  simp only [Fintype.card_prod,Fintype.card_fin] at hmk
  omega

/-- No restrictions on the middle coefficients, left/right maps, or the
integer tail slices. The first factor is the concrete weighted tetrahedron. -/
theorem grouped_gap {D m : ℕ} {J : Type*} [Fintype J]
    (S : J → Matrix (Fin D) (Fin D) ℤ)
    (h : ATG.Slices.RestrictsDiagonal (O := Fin m) (ATG.Slices.grouped ATG.TetrahedronR8.W3 S)) :
    m ≤ 3*D - ((3*D+48)/49) ∧ 49*m ≤ 48*(3*D) := by
  classical
  obtain ⟨X,Z,C,hc⟩ := h
  let T := ATG.Slices.grouped ATG.TetrahedronR8.W3 S
  let M := ∑ o, ATG.Slices.contraction T C o
  let U := M*Zᵀ
  let V := Mᵀ*Xᵀ
  have ⟨hu,hv,_⟩ := ATG.R8Split.split_data T X Z C hc
  change X*U=1 at hu
  change Z*V=1 at hv
  have hall : (Finset.univ : Finset (Fin m)) ⊆
      bad X U 2 ∪ bad Z V 2 ∪ bad X U 3 ∪ bad Z V 3 ∪ bad X U 5 ∪ bad Z V 5 := by
    intro o _
    simp only [Finset.mem_union,bad_iff]
    have hh := original_slice_six S X Z U V o (C o) (hc o)
    simpa only [or_assoc] using hh
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm := ATG.R8Count.six_cover (3*D-m) _ _ _ _ _ _ hall
    (budget_eight X U hu 2) (budget_eight Z V hv 2)
    (budget_eight X U hu 3) (budget_eight Z V hv 3)
    (budget_eight X U hu 5) (budget_eight Z V hv 5)
  have hmk := outer_ker_size X U hu
  simp only [Fintype.card_prod,Fintype.card_fin] at hmk hm
  apply ATG.R8Count.exact_gap (3*D) m (3*D-m) (by omega) hm

#print axioms blocks_entry
#print axioms blocks_apply
#print axioms bad_iff
#print axioms budget_eight
#print axioms grouped_gap
end TomovR9
