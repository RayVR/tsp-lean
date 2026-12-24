import WeakBalance

/-!
# The cost of a weak price at one vertex

At a vertex with two permitted positive pair coefficients, delete
the smaller positive coefficient. This gives an ordinary price.
The lost term and the comparison must pay the entire excess of
the optimal repair rate.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

private theorem remove_coefficient {Z : Fin 4 → ℝ} (hs : Z 1 + Z 2 + Z 3 = 0)
    (h3 : Z 0 + 2 * Z 3 ≤ 0) :
    ∃ z : Fin 4 → ℝ, PriceBound z ∧
      ∀ j, Z j - z j ≤ max 0 (min (Z 0 + 2 * Z 1) (Z 0 + 2 * Z 2)) / 3 := by
  let b := max 0 (min (Z 0 + 2 * Z 1) (Z 0 + 2 * Z 2))
  have hb : 0 ≤ b := le_max_left _ _
  obtain ⟨j,hj,hle⟩ : ∃ j : Fin 4, (j = 1 ∨ j = 2) ∧ Z 0 + 2 * Z j ≤ b := by
    rcases le_total (Z 0 + 2 * Z 1) (Z 0 + 2 * Z 2) with h|h
    · exact ⟨1,.inl rfl,(min_eq_left h) ▸ le_max_right _ _⟩
    exact ⟨2,.inr rfl,(min_eq_right h) ▸ le_max_right _ _⟩
  let z (i : Fin 4) := Z i - b/6 * (2 - 3 * stateDiff i j)
  have hsum : z 1 + z 2 + z 3 = 0 := by
    rcases hj with rfl|rfl <;> simp +decide [z,stateDiff] <;> linarith only [hs]
  have hj' : z 0 + 2*z j ≤ 0 := by
    simp [z,stateDiff]
    linarith only [hle]
  have h3' : z 0 + 2*z 3 ≤ 0 := by
    rcases hj with rfl|rfl <;> simp +decide [z,stateDiff] <;> linarith only [h3]
  refine ⟨z,⟨hsum.le,?_⟩,?_⟩
  · have h : ∀ j i k : Fin 4, (j = 1 ∨ j = 2) → i ≠ 0 → k ≠ 0 → i ≠ k →
        i = j ∨ i = 3 ∨ k = j ∨ k = 3 := by intros; omega
    intro i k hi hk hne
    rcases h j i k hj hi hk hne with rfl|rfl|rfl|rfl
    · exact .inl hj'
    · exact .inl h3'
    · exact .inr hj'
    exact .inr h3'
  intro i
  change Z i - z i ≤ b / 3
  unfold z stateDiff
  split <;> linarith only [hb]

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {f : E} {r q : Fin 4 → E} {s k : Fin 4}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {Z : Fin 4 → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ l : ℝ}

/-- The rate gap gives a simultaneous lower bound for each of
the two exceptional prices when the comparison alone costs too little. -/
theorem BalancedTest.weak_gap
    (h : BalancedTest g u r s w (fun y => (∑ v, C v y) + l * (2 - 3 * diff (y (r k)) (y f)))
      ρ p x H)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (hp : RootedPrices g u)
    (ht : t ≠ u) (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v)) (hu : C u = fun _ => 0)
    (hq : Function.Injective q) (hq' : univ.image q = star g t)
    (hz : Z 1 + Z 2 + Z 3 = 0) (hz3 : Z 0 + 2*Z 3 ≤ 0)
    (hread : ∀ y, C t y = Z (cutState (y ∘ q))) (hl : 0 ≤ l) :
    6 * ρ - 1 ≤ 2 * l + max 0 (min (Z 0 + 2 * Z 1) (Z 0 + 2 * Z 2)) / 3 := by
  obtain ⟨z,hz',hle⟩ := remove_coefficient hz hz3
  let D (v : V) (y : E → Bool) := if v = t then z (cutState (y ∘ q)) else C v y
  have hD (v) : StarPrice (star g v) (D v) := by
    by_cases hv : v = t
    · subst v
      exact ⟨q,hq,hq',z,hz',fun y => if_pos rfl⟩
    simpa [D,hv] using hC v hv
  obtain ⟨j,y,F,hy,hcost⟩ := test_of_reply hr hi (hp w h.prices.1 D hD
    (by simp [D,ht.symm,hu])) s
  let b := max 0 (min (Z 0 + 2 * Z 1) (Z 0 + 2 * Z 2))
  have hi' (i : Fin 3) :
      rowExcess w C (y i) (F i) + l * (2 - 3 * diff (y i (r k)) (y i f)) ≤
        rowExcess w D (y i) (F i) + (2*l + b/3) := by
    have hsub : (∑ v, C v (y i)) - ∑ v, D v (y i) ≤ b/3 := by
      rw [← sum_sub_distrib,sum_eq_single_of_mem t (mem_univ _)]
      · rw [hread,show D t (y i) = _ from if_pos rfl]
        exact hle _
      intro v _ hv
      simp [D,hv]
    unfold rowExcess diff
    split <;> linarith only [hsub,hl]
  have hh := (h.excess hy).trans (sum_le_sum fun i _ => hi' i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  change 6 * ρ - 1 ≤ 2 * l + b / 3
  linarith only [hh,hcost]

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
