import Rungs.Price

/-!
# Exact lists of walks for all signed prices
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}

def Schedule (g : E → V × V) (t : E → 𝔽) (d a b : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ L : Fin (d*q) → E × Slot → City V × City V,
    (∀ i, Walk (L i)) ∧ ∀ c : City V → City V → ℝ, (∀ x, c x x = 0) →
      (∑ i, price c (L i)) =
        q * (a * (∑ e, horizontal g t c e) + b * ∑ x, vertical c x)

theorem schedule (hg : Core g) (t : E → 𝔽) (v : V) {p : ℝ} (h : Cover g p)
    {d a b : ℕ} (hd : 0 < d)
    (ha : railRate p = (a : ℝ) / d) (hb : rungRate p = (b : ℝ) / d) :
    Schedule g t d a b := by
  let w : Edge V E → ℕ := Sum.elim (fun _ => b) (fun _ => a)
  have hv (c : City V → City V → ℝ) :
      (∑ i, (w i : ℝ) * c (graph g t i).1 (graph g t i).2) =
        a * (∑ e, horizontal g t c e) + b * ∑ x, vertical c x := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,add_comm]
    simp [mul_sum,graph,w,horizontal,vertical,rung]
  obtain ⟨q,hq,L,hL,hc⟩ := walk_list (I := E × Slot) (graph g t) w hd (by
    intro c cz
    obtain ⟨L,hL,hw⟩ := signed_price hg t v h c cz
    refine ⟨L,hL,hw.trans_eq ?_⟩
    rw [ha,hb,hv]
    ring)
  exact ⟨q,hq,L,hL,fun c cz => (hc c cz).trans (by rw [hv])⟩

/-- Half the rungs and two thirds of the rails, even in the presence of two-edge cuts. -/
theorem basic_schedule (hg : Core g) (t : E → 𝔽) (v : V) : Schedule g t 6 4 3 := by
  refine schedule hg t v (hg.uniform_cover (p := 0) le_rfl (by norm_num) (by simp))
    (by decide) ?_ ?_ <;> norm_num [railRate,rungRate]

/-- A cover of the two-edge cuts at mass one eighth gives an exact common rate. -/
theorem equal_schedule (hg : Core g) (t : E → 𝔽) (v : V) (h : Cover g (1/8)) :
    Schedule g t 8 5 5 := by
  refine schedule hg t v h (by decide) ?_ ?_ <;> norm_num [railRate,rungRate]

/-- Every base of minimum cut three admits a five-eighths schedule for every twist. -/
theorem three_schedule (hg : Core g) (t : E → 𝔽) (v : V)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f) : Schedule g t 8 5 5 :=
  equal_schedule hg t v (cover_of_three hc (by norm_num) (by norm_num))

/-- M is at least 32 and at least the base order. Each rung occurs at most as often as a rail. -/
theorem strict_schedule (hg : Core g) (t : E → 𝔽) (v : V)
    {m : ℕ} (hm : 32 ≤ m) (hn : Fintype.card V ≤ m) :
    Schedule g t (6*m) (4*m-8) (3*m+24) := by
  have h₁ : (32:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : 0 < (m:ℝ) := by linarith
  have hp : 4 / (m:ℝ) * Fintype.card V ≤ 4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm']
    linarith [show (Fintype.card V : ℝ) ≤ m by exact_mod_cast hn]
  have h := hg.uniform_cover (by positivity) ((div_le_iff₀ hm').mpr (by linarith)) hp
  refine schedule hg t v h (by omega) ?_ ?_
  · rw [railRate,Nat.cast_sub (by omega : 8 ≤ 4*m)]
    push_cast
    field_simp
    ring
  rw [rungRate]
  push_cast
  field_simp
  ring

#print axioms three_schedule
#print axioms basic_schedule
#print axioms strict_schedule

end
end RailBridge.Rungs
