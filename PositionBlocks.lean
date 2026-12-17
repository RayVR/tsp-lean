import CyclicPositions

/-!
# Position blocks by division

Each vertex has a block index equal to `f v / B`.
The count of vertices before `u` is equal to the count in lower blocks plus the count in the same block.
For an injective map `f` and a positive `B`, the count in the same block is less than `B`.
-/

namespace OrderedCycle

variable {V : Type} [Fintype V]

/-- The count of vertices that have the same block index as `u` and a lower value. -/
def withinBlock (f : V → ℕ) (B : ℕ) (u : V) : ℕ :=
  (Finset.univ.filter fun v => f v / B = f u / B ∧ f v < f u).card

/-- For an injective map `f` and a positive `B`, the count `withinBlock f B u` is less than `B`. -/
theorem withinBlock_lt (f : V → ℕ) (hf : Function.Injective f) (B : ℕ) (hp : 0 < B) (u : V) :
    withinBlock f B u < B := by
  have hle : withinBlock f B u ≤ (Finset.range (f u % B)).card := by
    refine Finset.card_le_card_of_injOn (fun v => f v % B) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_coe, Finset.mem_range]
      have hdv := Nat.mod_add_div (f v) B
      have hdu := Nat.mod_add_div (f u) B
      rw [hv.1] at hdv
      omega
    · intro v hv w hw hmod
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
      dsimp only at hmod
      have hdv := Nat.mod_add_div (f v) B
      have hdw := Nat.mod_add_div (f w) B
      rw [hv.1] at hdv
      rw [hw.1] at hdw
      apply hf
      omega
  rw [Finset.card_range] at hle
  exact lt_of_le_of_lt hle (Nat.mod_lt (f u) hp)

/-- The count `beforeCount f u` is equal to the count in lower blocks plus `withinBlock f B u`. -/
theorem count_split (f : V → ℕ) (B : ℕ) (u : V) :
    beforeCount f u = (Finset.univ.filter fun v => f v / B < f u / B).card + withinBlock f B u := by
  have hdisj :
      Disjoint (Finset.univ.filter fun v => f v / B < f u / B)
        (Finset.univ.filter fun v => f v / B = f u / B ∧ f v < f u) := by
    rw [Finset.disjoint_filter]
    intro v _ hlt heq
    exact ne_of_lt hlt heq.1
  have hunion :
      (Finset.univ.filter fun v => f v < f u) =
        (Finset.univ.filter fun v => f v / B < f u / B).disjUnion
          (Finset.univ.filter fun v => f v / B = f u / B ∧ f v < f u) hdisj := by
    ext v
    simp only [Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      have hle : f v / B ≤ f u / B := Nat.div_le_div_right (le_of_lt hlt)
      rcases lt_or_eq_of_le hle with hdiv | hdiv
      · exact Or.inl hdiv
      · exact Or.inr ⟨hdiv, hlt⟩
    · rintro (hdiv | ⟨_, hlt⟩)
      · by_contra hge
        have hle : f u / B ≤ f v / B := Nat.div_le_div_right (Nat.le_of_not_lt hge)
        exact not_lt_of_ge hle hdiv
      · exact hlt
  rw [beforeCount, withinBlock, hunion, Finset.card_disjUnion]

#print axioms withinBlock_lt
#print axioms count_split

end OrderedCycle
