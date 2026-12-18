import TurnWeights

/-!
# An outer tight edge from a positive turn

A positive tight turn extends through other positive turns until its residual
edge is positive. Strict metric positivity makes each extension longer.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V : Type} [Fintype V]
/-- A shortest path for a positive residual edge contains the specified tight turn. -/
theorem outer_tight_edge
    {x : V → V → ℝ} {ρ : ℝ} {c : V → V → ℝ}
    {T : V → V → V → ℝ} {v a b : V}
    (hx : ∀ i j, 0 ≤ x i j) (hρ : 0 ≤ ρ)
    (hs : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hpos : ∀ i j, i ≠ j → 0 < c i j)
    (hT : ∀ z i j, 0 ≤ T z i j)
    (hTs : ∀ z i j, T z i j = T z j i)
    (hT0 : ∀ z i j, z = i ∨ z = j ∨ i = j → T z i j = 0)
    (htight : ∀ z i j, 0 < T z i j → c z i + c z j = c i j)
    (hvab : 0 < T v a b) :
    ∃ i j, 0 < residual (fun u w ↦ ρ * x u w) T i j ∧
      c i a + c a b + c b j = c i j := by
  let E : Finset (V × V) := univ.filter fun e ↦
    0 < joined T e.1 e.2 ∧ c e.1 a + c a b + c b e.2 = c e.1 e.2
  have hjoin0 : 0 < joined T a b := by
    apply lt_of_lt_of_le hvab
    unfold joined
    exact single_le_sum (fun z _ ↦ hT z a b) (mem_univ v)
  have habE : (a, b) ∈ E := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, hjoin0, ?_⟩
    rw [hd, hd]
    ring
  have hE : E.Nonempty := ⟨(a, b), habE⟩
  obtain ⟨e, heE, hemax⟩ := exists_max_image E (fun e ↦ c e.1 e.2) hE
  refine ⟨e.1, e.2, ?_, (mem_filter.mp heE).2.2⟩
  have hejoin := (mem_filter.mp heE).2.1
  have hepath := (mem_filter.mp heE).2.2
  by_contra hres
  have hresle : residual (fun u w ↦ ρ * x u w) T e.1 e.2 ≤ 0 := le_of_not_gt hres
  have hbase : 0 ≤ ρ * x e.1 e.2 := mul_nonneg hρ (hx _ _)
  have hused : 0 < used T e.1 e.2 + used T e.2 e.1 := by
    unfold residual at hresle
    change ρ * x e.1 e.2 - used T e.1 e.2 - used T e.2 e.1 +
      joined T e.1 e.2 ≤ 0 at hresle
    have hle : ρ * x e.1 e.2 + joined T e.1 e.2 ≤
        used T e.1 e.2 + used T e.2 e.1 := by linarith
    exact lt_of_lt_of_le (by linarith) hle
  have hside : 0 < used T e.1 e.2 ∨ 0 < used T e.2 e.1 := by
    by_cases h : 0 < used T e.1 e.2
    · exact Or.inl h
    exact Or.inr (by linarith [le_of_not_gt h])
  have used_exists {z i : V} (hu : 0 < used T z i) : ∃ j, 0 < T z i j := by
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hu.ne'
    exact ⟨j, (hT z i j).lt_of_ne hj.symm⟩
  rcases hside with hleft | hright
  · obtain ⟨k, hk⟩ := used_exists hleft
    have hik : e.1 ≠ k := by
      intro heq
      rw [hT0 e.1 e.2 k (Or.inr (Or.inl heq))] at hk
      exact (lt_irrefl 0) hk
    have hkjoin : 0 < joined T k e.2 := by
      have hterm : 0 < T e.1 k e.2 := by rwa [hTs e.1 k e.2]
      apply lt_of_lt_of_le hterm
      unfold joined
      exact single_le_sum (fun z _ ↦ hT z k e.2) (mem_univ e.1)
    have hkpath : c k a + c a b + c b e.2 = c k e.2 := by
      have hturn := htight e.1 e.2 k hk
      have hka := htri k e.1 a
      have hlow₁ := htri k a e.2
      have hlow₂ := htri a b e.2
      rw [hs e.2 k] at hturn
      rw [hs k e.1] at hka
      linarith
    have hkE : (k, e.2) ∈ E := mem_filter.mpr ⟨mem_univ _, hkjoin, hkpath⟩
    have hlong : c e.1 e.2 < c k e.2 := by
      have hturn := htight e.1 e.2 k hk
      rw [hs e.2 k] at hturn
      linarith [hpos e.1 k hik]
    exact (not_lt_of_ge (hemax _ hkE)) hlong
  · obtain ⟨k, hk⟩ := used_exists hright
    have hjk : e.2 ≠ k := by
      intro heq
      rw [hT0 e.2 e.1 k (Or.inr (Or.inl heq))] at hk
      exact (lt_irrefl 0) hk
    have hkjoin : 0 < joined T e.1 k := by
      apply lt_of_lt_of_le hk
      unfold joined
      exact single_le_sum (fun z _ ↦ hT z e.1 k) (mem_univ e.2)
    have hkpath : c e.1 a + c a b + c b k = c e.1 k := by
      have hturn := htight e.2 e.1 k hk
      have hbk := htri b e.2 k
      have hlow₁ := htri e.1 a k
      have hlow₂ := htri a b k
      rw [hs e.2 e.1] at hturn
      linarith
    have hkE : (e.1, k) ∈ E := mem_filter.mpr ⟨mem_univ _, hkjoin, hkpath⟩
    have hlong : c e.1 e.2 < c e.1 k := by
      have hturn := htight e.2 e.1 k hk
      rw [hs e.2 e.1] at hturn
      linarith [hpos e.2 k hjk]
    exact (not_lt_of_ge (hemax _ hkE)) hlong

#print axioms outer_tight_edge

end
end FractionalCuts
