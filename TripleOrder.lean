import OrderedCycle
import TripleMetric

/-!
The triple-city key puts a cyclic order on three ports for each vertex.
-/

namespace OrderedCycle

variable {V : Type}

/-- The key of a vertex and a port. -/
def tripleKey (f : V → ℕ) (z : V × Fin 3) : ℕ := 3 * f z.1 + z.2.val

/-- The triple key is injective when the base key is injective. -/
theorem tripleKey_injective {f : V → ℕ} (h : Function.Injective f) :
    Function.Injective (tripleKey f) := by
  intro a b hab
  simp only [tripleKey] at hab
  have ha : a.2.val < 3 := a.2.isLt
  have hb : b.2.val < 3 := b.2.isLt
  have h1 : f a.1 = f b.1 := by omega
  have h2 : a.2.val = b.2.val := by omega
  exact Prod.ext (h h1) (Fin.ext h2)

private theorem triple_next_of_rhs (f : V → ℕ) (h : Function.Injective f) (u v : V × Fin 3)
    (hrhs : (u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
      (u.2 = 2 ∧ v.2 = 0 ∧ OrderedCycle.next f u.1 v.1)) :
    OrderedCycle.next (tripleKey f) u v := by
  rcases hrhs with ⟨h1, h2⟩ | ⟨hu2, hv2, hnext⟩
  · refine ⟨?_, ?_⟩
    · intro huv
      have : u.2.val = v.2.val := by rw [huv]
      omega
    · intro w hw
      simp only [Between, tripleKey, h1] at hw
      omega
  · refine ⟨?_, ?_⟩
    · intro huv
      exact hnext.1 (congrArg Prod.fst huv)
    · intro w hw
      apply hnext.2 w.1
      have hne : f u.1 ≠ f v.1 := fun hf => hnext.1 (h hf)
      have hwlt : w.2.val < 3 := w.2.isLt
      simp only [Between, tripleKey, hu2, hv2, Fin.val_two, Fin.val_zero] at hw ⊢
      omega

/-- A cyclic successor in the triple key goes to the next port on the same vertex or to a base successor. -/
theorem triple_next_iff [Fintype V] (hV : 2 ≤ Fintype.card V) (f : V → ℕ)
    (h : Function.Injective f) (u v : V × Fin 3) :
    OrderedCycle.next (tripleKey f) u v ↔ (u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
      (u.2 = 2 ∧ v.2 = 0 ∧ OrderedCycle.next f u.1 v.1) := by
  constructor
  · intro huv
    by_cases hu2 : u.2 = 2
    · letI : LinearOrder V :=
        LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
      obtain ⟨x, hx⟩ := OrderedCycle.exists_next hV f u.1
      have hv' : OrderedCycle.next (tripleKey f) u (x, 0) :=
        triple_next_of_rhs f h u (x, 0) (Or.inr ⟨hu2, rfl, hx⟩)
      have hv : v = (x, 0) :=
        OrderedCycle.next_unique (tripleKey f) (tripleKey_injective h) huv hv'
      right
      subst hv
      exact ⟨hu2, rfl, hx⟩
    · have hlt : u.2.val + 1 < 3 := by
        have h3 : u.2.val < 3 := u.2.isLt
        have hne2 : u.2.val ≠ 2 := fun hval => hu2 (Fin.ext hval)
        omega
      let v' : V × Fin 3 := (u.1, ⟨u.2.val + 1, hlt⟩)
      have hv' : OrderedCycle.next (tripleKey f) u v' :=
        triple_next_of_rhs f h u v' (Or.inl ⟨rfl, rfl⟩)
      have hv : v = v' :=
        OrderedCycle.next_unique (tripleKey f) (tripleKey_injective h) huv hv'
      left
      subst hv
      exact ⟨rfl, rfl⟩
  · exact triple_next_of_rhs f h u v

/-- A triple cyclic successor has unit cost when base successors are directed arcs. -/
theorem triple_cheap [Fintype V] (hV : 2 ≤ Fintype.card V) (f : V → ℕ)
    (h : Function.Injective f) (A : V → V → Prop) (u v : V × Fin 3)
    (hn : OrderedCycle.next (tripleKey f) u v)
    (ha : OrderedCycle.next f u.1 v.1 → A u.1 v.1) :
    TripleMetric.cost A u v = 1 := by
  rw [TripleMetric.cost_eq_one_iff]
  refine ⟨hn.1, ?_⟩
  rcases (triple_next_iff hV f h u v).mp hn with ⟨h1, h2⟩ | ⟨hu2, hv2, hnext⟩
  · left
    refine ⟨h1, ?_⟩
    have hu : u.2.val < 3 := u.2.isLt
    have hv : v.2.val < 3 := v.2.isLt
    by_cases h0 : u.2 = 0
    · left
      refine ⟨h0, Fin.ext ?_⟩
      simp only [h0, Fin.val_zero] at h2
      omega
    · right
      right
      left
      have hu1 : u.2 = 1 := Fin.ext (by
        have hne0 : u.2.val ≠ 0 := fun hval => h0 (Fin.ext hval)
        omega)
      refine ⟨hu1, Fin.ext ?_⟩
      simp only [hu1, Fin.val_one] at h2
      omega
  · right
    left
    exact ⟨hu2, hv2, ha hnext⟩

#print axioms tripleKey_injective
#print axioms triple_next_iff
#print axioms triple_cheap

end OrderedCycle
