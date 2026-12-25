import WeakTransfer

/-!
# The cost of a weak price at one vertex

The ordinary tests give distributions for either mark.
The comparison and the monochrome probability at the other
coefficient must cover the excess of the optimal repair rate.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {f : E} {r q : Fin 4 → E} {s k : Fin 4}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {Z : Fin 4 → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ l : ℝ}

/-- The rate gap gives a simultaneous lower bound for each of
the two exceptional prices when the comparison alone costs too little. -/
theorem BalancedTest.weak_gap
    (h : BalancedTest g u r s w (fun y => (∑ v, C v y) + l * (2 - 3 * diff (y (r k)) (y f)))
      ρ p x H)
    (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (hp : RootedPrices g u)
    (ht : t ≠ u) (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v)) (hu : C u = fun _ => 0)
    (hq : Function.Injective q) (hq' : univ.image q = star g t)
    (hz : Z 1 + Z 2 + Z 3 = 0) (hz3 : Z 0 + 2*Z 3 ≤ 0)
    (hread : ∀ y, C t y = Z (cutState (y ∘ q))) (hl : 0 ≤ l) :
    6 * ρ - 1 ≤ 2 * l + max 0 (min (Z 0 + 2 * Z 1) (Z 0 + 2 * Z 2)) / 3 := by
  obtain ⟨m,j,hj,hmin⟩ : ∃ m j : Fin 4, (m = 1 ∧ j = 2 ∨ m = 2 ∧ j = 1) ∧
      min (Z 0 + 2 * Z 1) (Z 0 + 2 * Z 2) = Z 0 + 2 * Z j := by
    rcases le_total (Z 0 + 2 * Z 1) (Z 0 + 2 * Z 2) with h|h
    · exact ⟨2,1,.inr ⟨rfl,rfl⟩,min_eq_left h⟩
    exact ⟨1,2,.inl ⟨rfl,rfl⟩,min_eq_right h⟩
  have hm : m ≠ 0 := by rcases hj with h|h <;> omega
  obtain ⟨J,hJ,a,y,F,b,hc,he,ha⟩ := hp.with_mark hg hr hi s ht hC hu hq hq' hm
  obtain ⟨hb,hs⟩ := h.mark_loss b hc hq hq' hz hz3 hread hj he ha
  have h0 : 0 ≤ sep a y (r k) f := by
    refine sum_nonneg fun i _ => mul_nonneg (b.mass.1 i) ?_
    unfold diff
    split <;> norm_num
  rw [hmin]
  linarith only [hb,mul_le_mul_of_nonneg_left hs (le_max_left 0 (Z 0 + 2 * Z j)),
    mul_nonneg hl h0]

omit [Fintype V] in
/-- Edges at the deleted root cannot have positive price. -/
theorem BalancedTest.root_free {c : (E → Bool) → ℝ}
    (h : BalancedTest g u r s w c ρ p x H) (d) (hd : d ∈ star g u) : w d = 0 := by
  refine (h.prices.1 d).eq_or_lt.resolve_right ?_ |>.symm
  intro hw
  have hz : (∑ i, if d ∈ H i then p i else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    split
    next hi =>
      refine (h.mass.1 i).eq_or_lt.resolve_right ?_ |>.symm
      intro hp
      have ht : ∀ b, Away g u (color (x i) b ∪ (H i).erase d) := by
        intro b y hy
        apply h.away i b y
        intro e he h₁ h₂
        have hne : e ≠ d := by rintro rfl; simp [star,h₁,h₂] at hd
        apply hy e _ h₁ h₂
        exact (mem_union.mp he).elim (fun h => mem_union_left _ h)
          (fun h => mem_union_right _ (mem_erase.mpr ⟨hne,h⟩))
      have hm := h.cheapest i hp _ ht
      linarith only [hm,add_sum_erase (H i) w hi,hw]
    rfl
  linarith only [hz,h.paid d hw,h.high]

#print axioms BalancedTest.weak_gap
#print axioms BalancedTest.root_free

end
end RailBridge.Paired
