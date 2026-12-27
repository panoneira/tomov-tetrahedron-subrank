import Lean

/- A local lemma for the three *fixed* primes in Tomov's weighted tetrahedron.
   No external packages. The two contraction images are sets of 3-vectors closed
   under this one integral linear combination; the two sets need not coincide. -/
namespace TomovR9
abbrev V := Fin 3 → Int
def mix (x y z : V) : V := fun j => 15*x j + 10*y j + 6*z j
def Side (p : Int) (L : V → Prop) : Prop := ∀ x, L x → ∀ j, p ∣ x j
def Prod (p : Int) (x y : V) : Prop := ∀ i j, p ∣ x i*y j
def C (x y : V) : Prop := Prod 2 x y ∨ Prod 3 x y ∨ Prod 5 x y

private theorem obtain_bad {p : Int} {L : V → Prop} (h : ¬Side p L) :
    ∃ x, L x ∧ ∃ j, ¬p ∣ x j := by
  apply Classical.byContradiction
  intro hh
  apply h
  intro x hL j
  apply Classical.byContradiction
  intro hbad
  exact hh ⟨x,hL,j,hbad⟩

private theorem factor2 (x y : Int) (hx : ¬(2:Int) ∣ x) (hy : ¬(2:Int) ∣ y) :
    ¬(2:Int) ∣ x*y := by
  intro h
  have ha : x%2 = 1 := by omega
  have hb : y%2 = 1 := by omega
  have hh : (x*y)%2 = 0 := by omega
  rw [Int.mul_emod] at hh
  simp [ha,hb] at hh
private theorem factor3 (x y : Int) (hx : ¬(3:Int) ∣ x) (hy : ¬(3:Int) ∣ y) :
    ¬(3:Int) ∣ x*y := by
  intro h
  have ha : x%3 = 1 ∨ x%3 = 2 := by omega
  have hb : y%3 = 1 ∨ y%3 = 2 := by omega
  have hh : (x*y)%3 = 0 := by omega
  rw [Int.mul_emod] at hh
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb] at hh
private theorem factor5 (x y : Int) (hx : ¬(5:Int) ∣ x) (hy : ¬(5:Int) ∣ y) :
    ¬(5:Int) ∣ x*y := by
  intro h
  have ha : x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 := by omega
  have hb : y%5 = 1 ∨ y%5 = 2 ∨ y%5 = 3 ∨ y%5 = 4 := by omega
  have hh : (x*y)%5 = 0 := by omega
  rw [Int.mul_emod] at hh
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;> simp [ha,hb] at hh

theorem six_sides (L R : V → Prop)
    (hL : ∀ x y z, L x → L y → L z → L (mix x y z))
    (hR : ∀ x y z, R x → R y → R z → R (mix x y z))
    (hc : ∀ x, L x → ∀ y, R y → C x y) :
    Side 2 L ∨ Side 2 R ∨ Side 3 L ∨ Side 3 R ∨ Side 5 L ∨ Side 5 R := by
  apply Classical.byContradiction
  intro h
  have nl2 : ¬Side 2 L := fun z => h (Or.inl z)
  have nr2 : ¬Side 2 R := fun z => h (Or.inr (Or.inl z))
  have nl3 : ¬Side 3 L := fun z => h (Or.inr (Or.inr (Or.inl z)))
  have nr3 : ¬Side 3 R := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have nl5 : ¬Side 5 L := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have nr5 : ¬Side 5 R := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  obtain ⟨x2,hx2,i2,hi2⟩ := obtain_bad nl2
  obtain ⟨x3,hx3,i3,hi3⟩ := obtain_bad nl3
  obtain ⟨x5,hx5,i5,hi5⟩ := obtain_bad nl5
  obtain ⟨y2,hy2,j2,hj2⟩ := obtain_bad nr2
  obtain ⟨y3,hy3,j3,hj3⟩ := obtain_bad nr3
  obtain ⟨y5,hy5,j5,hj5⟩ := obtain_bad nr5
  obtain hh|hh|hh := hc _ (hL _ _ _ hx2 hx3 hx5) _ (hR _ _ _ hy2 hy3 hy5)
  · apply factor2 _ _ _ _ (hh i2 j2) <;> simp only [mix] <;> omega
  · apply factor3 _ _ _ _ (hh i3 j3) <;> simp only [mix] <;> omega
  · apply factor5 _ _ _ _ (hh i5 j5) <;> simp only [mix] <;> omega

#print axioms six_sides
end TomovR9
