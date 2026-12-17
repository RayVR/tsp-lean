import QuartetSolver

namespace TourDecomposition.Quartet
open Finset TreeBalance

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The costs differ by at most `ε` on distinct clean pairs. -/
def Within (q c : V → V → ℚ) (S : Finset V) (ε : ℚ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → |c u v - q u v| ≤ ε

/-- Each clean exchange has a gap of more than four error units. -/
def MarginOn (q : V → V → ℚ) (S A : Finset V) (ε : ℚ) : Prop :=
  ∀ u v x y,
    u ∈ S → v ∈ S → x ∈ S → y ∈ S →
    u ∉ A → x ∉ A → v ∈ A → y ∈ A →
    u ≠ x → v ≠ y →
      q u x + q v y + 4 * ε < q u v + q x y

/-- All permitted symmetric perturbations keep the strict exchanges at one cut. -/
def RobustOn (q : V → V → ℚ) (S A : Finset V) (ε : ℚ) : Prop :=
  ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q c S ε → StrictOn c S A

omit [LinearOrder V] [Fintype V] in
/-- A gauge-centered perturbation preserves a strict margin. -/
theorem strictOn_of_margin_of_within_gauge {q c : V → V → ℚ} {p : V → ℚ}
    {S A : Finset V} {ε : ℚ} (hm : MarginOn q S A ε)
    (hc : Within (fun i j => q i j + p i + p j) c S ε) : StrictOn c S A := by
  intro u v x y hu hv hx hy huA hxA hvA hyA hux hvy
  have huv : u ≠ v := fun h => huA (h ▸ hvA)
  have hxy : x ≠ y := fun h => hxA (h ▸ hyA)
  have hux' := hc u hu x hx hux
  have hvy' := hc v hv y hy hvy
  have huv' := hc u hu v hv huv
  have hxy' := hc x hx y hy hxy
  have hm' := hm u v x y hu hv hx hy huA hxA hvA hyA hux hvy
  rw [abs_le] at hux' hvy' huv' hxy'
  dsimp only at hux' hvy' huv' hxy'
  linarith

omit [LinearOrder V] [Fintype V] in
theorem robustOn_of_margin {q : V → V → ℚ} {S A : Finset V} {ε : ℚ}
    (hm : MarginOn q S A ε) : RobustOn q S A ε := by
  intro c _ hc
  apply strictOn_of_margin_of_within_gauge (p := fun _ => 0) hm
  simpa using hc

omit [LinearOrder V] [Fintype V] in
private theorem pair_ne_of_mem_not_mem {A : Finset V} {a b : V}
    (ha : a ∉ A) (hb : b ∈ A) : a ≠ b := fun h => ha (h ▸ hb)

omit [Fintype V] in
private theorem marginOn_of_robustOn {q : V → V → ℚ} {S A : Finset V} {ε : ℚ}
    (hq : ∀ u v, q u v = q v u) (hε : 0 ≤ ε) (hr : RobustOn q S A ε) :
    MarginOn q S A ε := by
  intro u v x y hu hv hx hy huA hxA hvA hyA hux hvy
  have huv : u ≠ v := pair_ne_of_mem_not_mem huA hvA
  have huy : u ≠ y := pair_ne_of_mem_not_mem huA hyA
  have hxv : x ≠ v := pair_ne_of_mem_not_mem hxA hvA
  have hxy : x ≠ y := pair_ne_of_mem_not_mem hxA hyA
  let edge := fun i j : V => ({i,j} : Finset V)
  let c : V → V → ℚ := fun i j => q i j +
    if edge i j = edge u x ∨ edge i j = edge v y then ε
    else if edge i j = edge u v ∨ edge i j = edge x y then -ε else 0
  have hedge (i j : V) : edge i j = edge j i := by
    unfold edge
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  have hcSymm : ∀ i j, c i j = c j i := by
    intro i j
    unfold c
    rw [hq i j,hedge i j]
  have hcWithin : Within q c S ε := by
    intro i _ j _ _
    unfold c
    split
    · simp [abs_of_nonneg hε]
    · split
      · simp [abs_of_nonneg hε]
      · simp [hε]
  have hstrict := hr c hcSymm hcWithin u v x y hu hv hx hy huA hxA hvA hyA hux hvy
  have hiux : edge u x = edge u x ∨ edge u x = edge v y := Or.inl rfl
  have hivy : edge v y = edge u x ∨ edge v y = edge v y := Or.inr rfl
  have huvux : edge u v ≠ edge u x := by
    intro h
    have : v ∈ edge u x := by rw [← h]; simp [edge]
    simp only [edge,mem_insert,mem_singleton] at this
    exact this.elim huv.symm (fun h => hxv h.symm)
  have huvvy : edge u v ≠ edge v y := by
    intro h
    have : u ∈ edge v y := by rw [← h]; simp [edge]
    simp only [edge,mem_insert,mem_singleton] at this
    exact this.elim (fun h => huv h) (fun h => huy h)
  have hxyux : edge x y ≠ edge u x := by
    intro h
    have : y ∈ edge u x := by rw [← h]; simp [edge]
    simp only [edge,mem_insert,mem_singleton] at this
    exact this.elim (fun h => huy h.symm) (fun h => hxy h.symm)
  have hxyvy : edge x y ≠ edge v y := by
    intro h
    have : x ∈ edge v y := by rw [← h]; simp [edge]
    simp only [edge,mem_insert,mem_singleton] at this
    exact this.elim (fun h => hxv h) (fun h => hxy h)
  have hiuv : edge u v = edge u v ∨ edge u v = edge x y := Or.inl rfl
  have hixy : edge x y = edge u v ∨ edge x y = edge x y := Or.inr rfl
  dsimp only [c] at hstrict
  rw [if_pos hiux,if_pos hivy,if_neg (not_or_intro huvux huvvy),if_pos hiuv,
    if_neg (not_or_intro hxyux hxyvy),if_pos hixy] at hstrict
  linarith

omit [Fintype V] in
/-- The exact radius at one cut is one fourth of its minimum clean exchange gap. -/
theorem robustOn_iff_marginOn {q : V → V → ℚ} {S A : Finset V} {ε : ℚ}
    (hq : ∀ u v, q u v = q v u) (hε : 0 ≤ ε) :
    RobustOn q S A ε ↔ MarginOn q S A ε := by
  exact ⟨marginOn_of_robustOn hq hε,robustOn_of_margin⟩

/-- The exact radius for fixed tree sides is the minimum radius of those sides. -/
theorem robust_sides_iff_margin_sides {q : V → V → ℚ} {S : Finset V}
    {t : BinTree V} {ε : ℚ} (hq : ∀ u v, q u v = q v u) (hε : 0 ≤ ε) :
    (∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q c S ε →
      ∀ A ∈ t.sides, StrictOn c S A) ↔
    ∀ A ∈ t.sides, MarginOn q S A ε := by
  constructor
  · intro h A hA
    apply marginOn_of_robustOn hq hε
    exact fun c hc hw => h c hc hw A hA
  · intro h c _ hc A hA
    apply strictOn_of_margin_of_within_gauge (p := fun _ => 0) (h A hA)
    simpa using hc

/-- The vertex shift and the perturbation keep all tree sides strict. -/
theorem strict_sides_of_margin_within_gauge {q c : V → V → ℚ} {p : V → ℚ}
    {S : Finset V} {t : BinTree V} {ε : ℚ}
    (hm : ∀ A ∈ t.sides, MarginOn q S A ε)
    (hc : Within (fun i j => q i j + p i + p j) c S ε) :
    ∀ A ∈ t.sides, StrictOn c S A := by
  intro A hA
  exact strictOn_of_margin_of_within_gauge (hm A hA) hc

#print axioms strictOn_of_margin_of_within_gauge
#print axioms robustOn_iff_marginOn
#print axioms robust_sides_iff_margin_sides
#print axioms strict_sides_of_margin_within_gauge

end TourDecomposition.Quartet
