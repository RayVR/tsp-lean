import UltrametricOutsideCut
namespace UltrametricUnanchoredCut
open TSPRealTours SelectedCutTours UltrametricOutsideCut
variable {V : Type*}

/-- All proper certified cuts hold for every optimum regardless of anchor. -/
theorem every_optimum_all_cuts (c U : V → V → ℝ)
    (hc : ∀ i j, c i j = c j i) (hu : StrongTriangle U)
    (hus : ∀ i j, U i j = U j i) (lower : ∀ i j, U i j ≤ c i j)
    (cuts : (V → Bool) → Prop) (r : V) (tour : List V) (ht : IsTour r tour)
    (cert : ∀ s, cuts s → (∃ v, s v = false) ∧ (∃ v, s v = true) ∧
      ∃ h A B : ℝ, A+B < h ∧
        (∀ i j, s i = true → s j = true → U i j ≤ h) ∧
        (∀ i j, s i = false → s j = true → h ≤ U i j) ∧
        (∀ i j, s i = true → s j = true → i ≠ j → c i j ≤ A) ∧
        (∀ i j, s i = false → s j = false → i ≠ j → c i j-U i j ≤ B))
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    ∀ s, cuts s → crossing s r tour r = 2 := by
  intro s hs
  obtain ⟨hnf,hnt,h,A,B,hm,hUI,hUL,hIC,hOR⟩ := cert s hs
  cases hr : s r
  · exact every_optimum_crosses_twice c U hc hu hus lower s r tour ht hr hnt
      h A B hm hUI hUL hIC hOR opt
  · rw [← crossing_compl]
    have hr' : sᶜ r = false := by simp [Bool.compl_eq_bnot,hr]
    have hn : ∃ v, sᶜ v = true := by
      obtain ⟨v,hv⟩ := hnf
      exact ⟨v,by simp [Bool.compl_eq_bnot,hv]⟩
    refine exactly_two c hc sᶜ r tour ht hr' hn ?_ opt
    intro i j k l hi hk hj hl hik hjl
    simp [Bool.compl_eq_bnot] at hi hk hj hl
    have h₁ := hUL j i hj hi
    have h₂ := hUL l k hl hk
    have hI : U i k ≤ max (U j i) (U l k) :=
      (hUI i k hi hk).trans (h₁.trans (le_max_left _ _))
    have hmin : h ≤ min (U j i) (U l k) := le_min h₁ h₂
    have hg := pointwise_exchange c U hu hus j i l k hI (lower j i) (lower l k)
      (by linarith only [hmin,hm,hIC i k hi hk hik,hOR j l hj hl hjl])
    rw [hc j i, hc l k] at hg
    linarith only [hg]

#print axioms every_optimum_all_cuts
end UltrametricUnanchoredCut
