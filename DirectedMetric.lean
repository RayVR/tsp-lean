import DirectedBase
import SelectedCutTours

/-!
A directed graph with a `Spanning` weight function has a shortest-path metric.
Each tour in this metric gives a `Spanning` weight function with the same total weight.
-/

namespace DirectedGap
open TSPRealTours

/-- A finite directed walk in `g` with total weight `d`. -/
inductive route {V E : Type} (g : E → V × V) (w : E → ℕ) : V → V → ℕ → Prop
  | refl (u : V) : route g w u u 0
  | edge (f : E) : route g w (g f).1 (g f).2 (w f)
  | trans {u v z : V} {d₁ d₂ : ℕ} :
      route g w u v d₁ → route g w v z d₂ → route g w u z (d₁ + d₂)

private theorem route_pos {V E : Type} {g : E → V × V} {w : E → ℕ}
    (hw : ∀ f, 1 ≤ w f) {u v : V} {d : ℕ} (hr : route g w u v d) (hne : u ≠ v) :
    1 ≤ d := by
  induction hr with
  | refl u => exact absurd rfl hne
  | edge f => exact hw f
  | @trans u v z d₁ d₂ _ _ ih₁ ih₂ =>
    by_cases huv : u = v
    · subst huv
      have h₂ := ih₂ hne
      omega
    · have h₁ := ih₁ huv
      omega

/-- A `Spanning` weight function gives a finite directed walk between each pair of vertices. -/
theorem reachable {V E : Type} [Fintype E] {g : E → V × V} (w : E → ℕ)
    (hc : ∃ y : E → ℕ, Spanning g y) (u v : V) :
    ∃ d : ℕ, route g w u v d := by
  classical
  obtain ⟨y, hy⟩ := hc
  let x : V → Bool := fun t => decide (∃ d, route g w u t d)
  by_contra hnv
  have hxu : x u = true := by
    simp only [x, decide_eq_true_eq]
    exact ⟨0, route.refl u⟩
  have hxv : x v = false := by
    simp only [x, decide_eq_false_iff_not]
    exact hnv
  have hstep : ∀ f, x (g f).1 = true → x (g f).2 = true := by
    intro f hf
    simp only [x, decide_eq_true_eq] at hf ⊢
    obtain ⟨d, hd⟩ := hf
    exact ⟨d + w f, route.trans hd (route.edge f)⟩
  have hfv : flux g y x = -(variation g y x : ℤ) := by
    unfold flux variation
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    cases h1 : x (g f).1 <;> cases h2 : x (g f).2
    · simp
    · simp
    · exact absurd (hstep f h1) (by simp [h2])
    · simp
  have hvar : 2 ≤ variation g y x := hy.2 x ⟨u, v, by simp [hxu, hxv]⟩
  have hflux : flux g y x = 0 := hy.1 x
  omega

private theorem flux_add {V E : Type} [Fintype E] (g : E → V × V)
    (z₁ z₂ : E → ℕ) (x : V → Bool) :
    flux g (fun f => z₁ f + z₂ f) x = flux g z₁ x + flux g z₂ x := by
  unfold flux
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  push_cast
  ring

private theorem variation_add {V E : Type} [Fintype E] (g : E → V × V)
    (z₁ z₂ : E → ℕ) (x : V → Bool) :
    variation g (fun f => z₁ f + z₂ f) x = variation g z₁ x + variation g z₂ x := by
  unfold variation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

private theorem abs_flux_le_variation {V E : Type} [Fintype E] (g : E → V × V)
    (z : E → ℕ) (x : V → Bool) :
    |flux g z x| ≤ (variation g z x : ℤ) := by
  unfold flux variation
  rw [Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun f _ => ?_
  cases h1 : x (g f).1 <;> cases h2 : x (g f).2 <;> simp

private theorem route_to_vec {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {w : E → ℕ} {u v : V} {d : ℕ} (hr : route g w u v d) :
    ∃ z : E → ℕ, (∑ f, w f * z f) = d ∧
      ∀ x : V → Bool, flux g z x = (if x u then 1 else 0) - (if x v then 1 else 0) := by
  induction hr with
  | refl u =>
    exact ⟨fun _ => 0, by simp, fun x => by simp [flux]⟩
  | edge e =>
    refine ⟨fun f => if f = e then 1 else 0, ?_, fun x => ?_⟩
    · simp
    · unfold flux
      simp
  | @trans u v z d₁ d₂ _ _ ih₁ ih₂ =>
    obtain ⟨z₁, hw₁, hf₁⟩ := ih₁
    obtain ⟨z₂, hw₂, hf₂⟩ := ih₂
    refine ⟨fun f => z₁ f + z₂ f, ?_, fun x => ?_⟩
    · simp only [mul_add, Finset.sum_add_distrib, hw₁, hw₂]
    · rw [flux_add, hf₁, hf₂]
      ring

private theorem step_crossing_le_variation {V E : Type} [Fintype E]
    {g : E → V × V} {z : E → ℕ} {u v : V} {x : V → Bool}
    (hf : flux g z x = (if x u then 1 else 0) - (if x v then 1 else 0)) :
    (if x u != x v then 1 else 0) ≤ variation g z x := by
  have habs := abs_flux_le_variation g z x
  rw [hf] at habs
  cases hu : x u <;> cases hv : x v <;> simp [hu, hv] at habs ⊢ <;> omega

private theorem path_to_vec {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {w : E → ℕ} {c : V → V → ℝ}
    (hstep : ∀ u v, ∃ d : ℕ, route g w u v d ∧ c u v = d)
    (a b : V) (l : List V) :
    ∃ z : E → ℕ,
      pathCost c a l b = ((∑ f, w f * z f : ℕ) : ℝ) ∧
      (∀ x : V → Bool, flux g z x = (if x a then 1 else 0) - (if x b then 1 else 0)) ∧
      (∀ x : V → Bool, SelectedCutTours.crossing x a l b ≤ variation g z x) := by
  induction l generalizing a with
  | nil =>
    obtain ⟨d, hr, hcd⟩ := hstep a b
    obtain ⟨z, hwd, hfz⟩ := route_to_vec hr
    refine ⟨z, ?_, hfz, fun x => ?_⟩
    · simp [pathCost, hcd, hwd]
    · simpa [SelectedCutTours.crossing] using step_crossing_le_variation (hfz x)
  | cons v l ih =>
    obtain ⟨d₁, hr₁, hcd₁⟩ := hstep a v
    obtain ⟨z₁, hw₁, hf₁⟩ := route_to_vec hr₁
    obtain ⟨z₂, hc₂, hf₂, hv₂⟩ := ih v
    refine ⟨fun f => z₁ f + z₂ f, ?_, fun x => ?_, fun x => ?_⟩
    · simp only [pathCost, hcd₁, ← hw₁, hc₂, mul_add, Finset.sum_add_distrib, Nat.cast_add]
    · rw [flux_add, hf₁, hf₂]
      ring
    · rw [SelectedCutTours.crossing, variation_add]
      exact Nat.add_le_add (step_crossing_le_variation (hf₁ x)) (hv₂ x)

private theorem one_le_up_of_mem {V : Type} (s : V → Bool) (a : V) (l : List V) (b : V)
    (ha : s a = false) (h : ∃ v ∈ l, s v = true) :
    1 ≤ SelectedCutTours.up s a l b := by
  induction l generalizing a with
  | nil => simp at h
  | cons c l ih =>
    cases hc : s c
    · obtain ⟨v, hv, hvs⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · simp [hc] at hvs
      · simpa [SelectedCutTours.up, ha, hc] using ih c hc ⟨v, hv, hvs⟩
    · simp [SelectedCutTours.up, ha, hc]

private theorem two_le_crossing_of_tour {V : Type} {a : V} {l : List V}
    (ht : IsTour a l) (x : V → Bool) (hnc : ∃ u v, x u ≠ x v) :
    2 ≤ SelectedCutTours.crossing x a l a := by
  obtain ⟨u, v, huv⟩ := hnc
  have hne : ∃ t, x t ≠ x a := by
    by_cases hua : x u = x a
    · exact ⟨v, by rwa [← hua, ne_comm]⟩
    · exact ⟨u, hua⟩
  obtain ⟨t, hta⟩ := hne
  have htne : t ≠ a := fun h => hta (congrArg x h)
  have htmem : t ∈ l := (ht.2.2 t).resolve_left htne
  cases ha : x a
  · have hts : x t = true := by
      cases h : x t <;> simp [ha, h] at hta ⊢
    have hup := one_le_up_of_mem x a l a ha ⟨t, htmem, hts⟩
    rw [SelectedCutTours.closed_crossing]
    omega
  · have hts : x t = false := by
      cases h : x t <;> simp [ha, h] at hta ⊢
    have hup := one_le_up_of_mem xᶜ a l a (by simp [ha]) ⟨t, htmem, by simp [hts]⟩
    rw [← SelectedCutTours.crossing_compl, SelectedCutTours.closed_crossing]
    omega

/-- A directed graph with positive edge weights and a `Spanning` weight function
has a shortest-path metric closure. -/
theorem metricClosure {V E : Type} [Fintype E] [DecidableEq E]
    (g : E → V × V) (w : E → ℕ) (hw : ∀ f, 1 ≤ w f)
    (hc : ∃ y : E → ℕ, Spanning g y) :
    ∃ c : V → V → ℝ,
      (∀ u, c u u = 0) ∧
      (∀ u v, u ≠ v → 1 ≤ c u v) ∧
      (∀ u v z, c u z ≤ c u v + c v z) ∧
      (∀ f, c (g f).1 (g f).2 ≤ w f) ∧
      (∀ u v, ∃ d : ℕ, route g w u v d ∧ c u v = d) ∧
      (∀ u v d, route g w u v d → c u v ≤ d) ∧
      (∀ a l, IsTour a l → ∃ z : E → ℕ, Spanning g z ∧
        pathCost c a l a = ((∑ f, w f * z f : ℕ) : ℝ)) := by
  classical
  have hreach : ∀ u v : V, ∃ d : ℕ, route g w u v d := reachable w hc
  let dist : V → V → ℕ := fun u v => Nat.find (hreach u v)
  let c : V → V → ℝ := fun u v => (dist u v : ℝ)
  have hdist_route : ∀ u v : V, route g w u v (dist u v) :=
    fun u v => Nat.find_spec (hreach u v)
  have hdist_min : ∀ {u v : V} {d : ℕ}, route g w u v d → dist u v ≤ d :=
    fun hr => Nat.find_min' (hreach _ _) hr
  have hstep : ∀ u v, ∃ d : ℕ, route g w u v d ∧ c u v = d :=
    fun u v => ⟨dist u v, hdist_route u v, rfl⟩
  refine ⟨c, ?_, ?_, ?_, ?_, hstep, ?_, ?_⟩
  · intro u
    have h0 : dist u u = 0 := Nat.le_zero.mp (hdist_min (route.refl u))
    simp [c, h0]
  · intro u v hne
    have h1 : 1 ≤ dist u v := route_pos hw (hdist_route u v) hne
    dsimp only [c]
    exact_mod_cast h1
  · intro u v z
    have htri : dist u z ≤ dist u v + dist v z :=
      hdist_min (route.trans (hdist_route u v) (hdist_route v z))
    dsimp only [c]
    exact_mod_cast htri
  · intro f
    have hedge : dist (g f).1 (g f).2 ≤ w f := hdist_min (route.edge f)
    dsimp only [c]
    exact_mod_cast hedge
  · intro u v d hd
    dsimp only [c]
    exact_mod_cast hdist_min hd
  · intro a l ht
    obtain ⟨z, hcost, hflux, hcross⟩ := path_to_vec hstep a a l
    refine ⟨z, ⟨fun x => ?_, fun x hnc => ?_⟩, hcost⟩
    · simp [hflux x]
    · exact (two_le_crossing_of_tour ht x hnc).trans (hcross x)

#print axioms reachable
#print axioms metricClosure

end DirectedGap
