import HyperbolicSharp
import HyperbolicGauge

/-!
Sharp local threshold for four-point hyperbolic metrics with a root city.

The rooted approximate ultrametric inequality with slack `2 * δ` gives the local margin
`h + 4 * δ < H`.
If a cost obeys all four-point inequalities on clean cities and the root city, the sharp margin is
`h + 3 * δ < H`.
Thus at `h + 4 * δ = H` with `0 < δ`, each optimal tour crosses the cut two times.

For each `k ≥ 1`, a `(3 * k + 2)`-city metric with an equidistant root city gives local gauge gap
`3 * δ - η` for `0 ≤ η ≤ δ` and `δ + η ≤ h`.
At `η = 0`, an optimal tour crosses the cut `2 * k` times.
For `0 < η ≤ δ`, each optimal tour crosses the cut `2 * k` times.
The parameters `k = 2` and `η = 0` give an eight-city witness with four crossings.
-/

namespace HyperbolicMetricSharp
open TSPRealTours SelectedCutTours GaugeUltrametricCut HyperbolicGauge HyperbolicSharp
open scoped BigOperators

section UniversalBound

variable {V : Type*}

private theorem gauge_eq_add_potential [DecidableEq V] (d : V → V → ℝ) (r₀ : V) (M : ℝ)
    {i j : V} (hij : i ≠ j) :
    HyperbolicGauge.gauge d r₀ M i j = d i j + (M - d i r₀) + (M - d j r₀) := by
  simp [HyperbolicGauge.gauge, hij]

/-- Four-point `δ`-hyperbolicity gives a strict clean exchange under `h + 3 * δ < H`. -/
theorem four_point_local_exchange [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (D : Finset V) (s : V → Bool)
    (hδ : 0 ≤ δ) (hgap : h + 3 * δ < H)
    (hd_symm : ∀ i j, i ∉ D → j ∉ D → d i j = d j i)
    (hfour : ∀ a b c w, a ∉ D → b ∉ D → c ∉ D → (w = r₀ ∨ w ∉ D) →
      d a c + d b w ≤ max (d a b + d c w) (d b c + d a w) + 2 * δ)
    (hin : ∀ v y, s v = true → s y = true → v ∉ D → y ∉ D → v ≠ y →
      HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → u ∉ D → v ∉ D →
      H ≤ HyperbolicGauge.gauge d r₀ M u v)
    {u v x y : V}
    (hu : s u = false) (hx : s x = false) (hv : s v = true) (hy : s y = true)
    (du : u ∉ D) (dv : v ∉ D) (dx : x ∉ D) (dy : y ∉ D)
    (hux : u ≠ x) (hvy : v ≠ y) :
    d u x + d v y < d u v + d x y := by
  have huv_ne : u ≠ v := fun heq => by rw [heq, hv] at hu; simp at hu
  have hxy_ne : x ≠ y := fun heq => by rw [heq, hy] at hx; simp at hx
  have huy_ne : u ≠ y := fun heq => by rw [heq, hy] at hu; simp at hu
  have hxv_ne : x ≠ v := fun heq => by rw [heq, hv] at hx; simp at hx
  let g := HyperbolicGauge.gauge d r₀ M
  have hguv : g u v = d u v + (M - d u r₀) + (M - d v r₀) :=
    gauge_eq_add_potential d r₀ M huv_ne
  have hgxy : g x y = d x y + (M - d x r₀) + (M - d y r₀) :=
    gauge_eq_add_potential d r₀ M hxy_ne
  have hguy : g u y = d u y + (M - d u r₀) + (M - d y r₀) :=
    gauge_eq_add_potential d r₀ M huy_ne
  have hgxv : g x v = d x v + (M - d x r₀) + (M - d v r₀) :=
    gauge_eq_add_potential d r₀ M hxv_ne
  have hgux : g u x = d u x + (M - d u r₀) + (M - d x r₀) :=
    gauge_eq_add_potential d r₀ M hux
  have hgvy : g v y = d v y + (M - d v r₀) + (M - d y r₀) :=
    gauge_eq_add_potential d r₀ M hvy
  have h1 : g v y ≤ h := hin v y hv hy dv dy hvy
  have h2 : H ≤ g u v := hcross u v hu hv du dv
  have h3 : H ≤ g x y := hcross x y hx hy dx dy
  have hr1 : g u x ≤ max (g u v) (g x v) + 2 * δ := by
    have h4 := hfour u v x r₀ du dv dx (Or.inl rfl)
    have hsym := hd_symm v x dv dx
    rcases le_total (d u v + d x r₀) (d v x + d u r₀) with hle | hle
    · rw [max_eq_right hle] at h4
      exact le_trans (by linarith only [h4, hsym, hgux, hgxv])
        (add_le_add_right (le_max_right _ _) (2 * δ))
    · rw [max_eq_left hle] at h4
      exact le_trans (by linarith only [h4, hgux, hguv])
        (add_le_add_right (le_max_left _ _) (2 * δ))
  have hr2 : g u x ≤ max (g u y) (g x y) + 2 * δ := by
    have h4 := hfour u y x r₀ du dy dx (Or.inl rfl)
    have hsym := hd_symm y x dy dx
    rcases le_total (d u y + d x r₀) (d y x + d u r₀) with hle | hle
    · rw [max_eq_right hle] at h4
      exact le_trans (by linarith only [h4, hsym, hgux, hgxy])
        (add_le_add_right (le_max_right _ _) (2 * δ))
    · rw [max_eq_left hle] at h4
      exact le_trans (by linarith only [h4, hgux, hguy])
        (add_le_add_right (le_max_left _ _) (2 * δ))
  have h4pt : g u y + g x v ≤ max (g u x + g v y) (g u v + g x y) + 2 * δ := by
    have h4 := hfour u x y v du dx dy (Or.inr dv)
    have hsym := hd_symm y v dy dv
    rcases le_total (d u x + d y v) (d x y + d u v) with hle | hle
    · rw [max_eq_right hle] at h4
      exact le_trans (by linarith only [h4, hguy, hgxv, hguv, hgxy])
        (add_le_add_right (le_max_right _ _) (2 * δ))
    · rw [max_eq_left hle] at h4
      exact le_trans (by linarith only [h4, hsym, hguy, hgxv, hgux, hgvy])
        (add_le_add_right (le_max_left _ _) (2 * δ))
  have hg_lt : g u x + g v y < g u v + g x y := by
    by_contra hnot
    have hge : g u v + g x y ≤ g u x + g v y := le_of_not_gt hnot
    rw [max_eq_left hge] at h4pt
    rcases le_total (g u v) (g x v) with hle1 | hle1
    · rw [max_eq_right hle1] at hr1
      rcases le_total (g u y) (g x y) with hle2 | hle2
      · rw [max_eq_right hle2] at hr2
        linarith only [hge, hr2, h1, h2, hgap, hδ]
      · rw [max_eq_left hle2] at hr2
        linarith only [hge, hr1, hr2, h4pt, h1, h2, h3, hgap]
    · rw [max_eq_left hle1] at hr1
      linarith only [hge, hr1, h1, h3, hgap, hδ]
  linarith only [hg_lt, hguv, hgxy, hgux, hgvy]

/-- A gauge gap above `3 * δ` limits clean crossings of an optimal tour to two. -/
theorem four_point_clean_crossings_le_two [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (D : Finset V) (s : V → Bool)
    (hδ : 0 ≤ δ) (hgap : h + 3 * δ < H)
    (hd_symm : ∀ i j, d i j = d j i)
    (hfour : ∀ a b c w, a ∉ D → b ∉ D → c ∉ D → (w = r₀ ∨ w ∉ D) →
      d a c + d b w ≤ max (d a b + d c w) (d b c + d a w) + 2 * δ)
    (hin : ∀ v y, s v = true → s y = true → v ∉ D → y ∉ D → v ≠ y →
      HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → u ∉ D → v ∉ D →
      H ≤ HyperbolicGauge.gauge d r₀ M u v)
    (r : V) (l : List V) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost d r l r ≤ pathCost d r l' r) :
    ((arcs r l r).toFinset.filter
      (fun edge => s edge.1 ≠ s edge.2 ∧ edge.1 ∉ D ∧ edge.2 ∉ D)).card ≤ 2 := by
  refine SelectedCutTours.clean_crossings_le_two d hd_symm s r l ht D ?_ ho
  intro u v x y hu hx hv hy du dv dx dy hux hvy
  exact four_point_local_exchange d r₀ M δ h H D s hδ hgap
    (fun i j _ _ => hd_symm i j) hfour hin hcross hu hx hv hy du dv dx dy hux hvy

/-- A gauge gap above `3 * δ` gives the `2 * D.card + 2` crossing bound. -/
theorem four_point_crossing_bound [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (D : Finset V) (s : V → Bool)
    (hδ : 0 ≤ δ) (hgap : h + 3 * δ < H)
    (hd_symm : ∀ i j, d i j = d j i)
    (hfour : ∀ a b c w, a ∉ D → b ∉ D → c ∉ D → (w = r₀ ∨ w ∉ D) →
      d a c + d b w ≤ max (d a b + d c w) (d b c + d a w) + 2 * δ)
    (hin : ∀ v y, s v = true → s y = true → v ∉ D → y ∉ D → v ≠ y →
      HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → u ∉ D → v ∉ D →
      H ≤ HyperbolicGauge.gauge d r₀ M u v)
    (r : V) (l : List V) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost d r l r ≤ pathCost d r l' r) :
    crossing s r l r ≤ 2 * D.card + 2 := by
  refine SelectedCutTours.crossing_bound d hd_symm s r l ht D ?_ ho
  intro u v x y hu hx hv hy du dv dx dy hux hvy
  exact four_point_local_exchange d r₀ M δ h H D s hδ hgap
    (fun i j _ _ => hd_symm i j) hfour hin hcross hu hx hv hy du dv dx dy hux hvy

/-- A gauge gap above `3 * δ` gives two crossings when all cities are clean. -/
theorem four_point_exactly_two [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (s : V → Bool)
    (hδ : 0 ≤ δ) (hgap : h + 3 * δ < H)
    (hd_symm : ∀ i j, d i j = d j i)
    (hfour : ∀ a b c w, d a c + d b w ≤ max (d a b + d c w) (d b c + d a w) + 2 * δ)
    (hin : ∀ v y, s v = true → s y = true → v ≠ y → HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → H ≤ HyperbolicGauge.gauge d r₀ M u v)
    (hnf : ∃ v, s v = false) (hnt : ∃ v, s v = true)
    (r : V) (l : List V) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost d r l r ≤ pathCost d r l' r) :
    crossing s r l r = 2 := by
  have hex : ∀ u v x y, s u = false → s x = false → s v = true → s y = true →
      u ≠ x → v ≠ y → d u x + d v y < d u v + d x y := by
    intro u v x y hu hx hv hy hux hvy
    exact four_point_local_exchange d r₀ M δ h H ∅ s hδ hgap
      (fun i j _ _ => hd_symm i j)
      (fun a b c w _ _ _ _ => hfour a b c w)
      (fun v y hv hy _ _ hne => hin v y hv hy hne)
      (fun u v hu hv _ _ => hcross u v hu hv)
      hu hx hv hy (Finset.not_mem_empty u) (Finset.not_mem_empty v)
      (Finset.not_mem_empty x) (Finset.not_mem_empty y) hux hvy
  cases hr : s r
  · exact SelectedCutTours.exactly_two d hd_symm s r l ht hr hnt hex ho
  · rw [← crossing_compl]
    have hr' : sᶜ r = false := by simp [Bool.compl_eq_bnot, hr]
    obtain ⟨v₀, hv₀⟩ := hnf
    refine SelectedCutTours.exactly_two d hd_symm sᶜ r l ht hr'
      ⟨v₀, by simp [Bool.compl_eq_bnot, hv₀]⟩ ?_ ho
    intro a b x y ha hx hb hy hax hby
    simp only [Pi.compl_apply, Bool.compl_eq_bnot, Bool.not_eq_false', Bool.not_eq_true']
      at ha hx hb hy
    rw [add_comm (d a x), hd_symm a b, hd_symm x y]
    exact hex b a y x hb hy ha hx hby hax

/-- At `h + 4 * δ = H` with `0 < δ`, no optimal tour can have four or more crossings. -/
theorem four_point_no_four_crossings_at_four_delta [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (s : V → Bool)
    (hδ : 0 < δ) (heq : h + 4 * δ = H)
    (hd_symm : ∀ i j, d i j = d j i)
    (hfour : ∀ a b c w, d a c + d b w ≤ max (d a b + d c w) (d b c + d a w) + 2 * δ)
    (hin : ∀ v y, s v = true → s y = true → v ≠ y → HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → H ≤ HyperbolicGauge.gauge d r₀ M u v)
    (hnf : ∃ v, s v = false) (hnt : ∃ v, s v = true)
    (r : V) (l : List V) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost d r l r ≤ pathCost d r l' r) :
    crossing s r l r = 2 ∧ ¬ 4 ≤ crossing s r l r := by
  have htwo := four_point_exactly_two d r₀ M δ h H s (le_of_lt hδ) (by linarith only [hδ, heq])
    hd_symm hfour hin hcross hnf hnt r l ht ho
  exact ⟨htwo, by omega⟩

end UniversalBound

section TourTightness

variable {V : Type*}

private theorem arcs_ne_of_nodup {x z : V} {xs : List V}
    (hn : (x :: xs).Nodup) (hz : z ∉ x :: xs) :
    ∀ e ∈ arcs x xs z, e.1 ≠ e.2 := by
  induction xs generalizing x with
  | nil =>
    intro e he
    simp only [arcs_nil, List.mem_singleton] at he
    subst he
    intro h
    exact hz (by simp [show z = x from h.symm])
  | cons y ys ih =>
    intro e he
    simp only [arcs_cons, List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      exact (List.nodup_cons.mp hn).1 (by simp [show x = y from h])
    · exact ih (List.nodup_cons.mp hn).2 (fun hm => hz (List.mem_cons_of_mem _ hm)) e he

private theorem arcs_ne_of_isTour {r : V} {l : List V} (ht : IsTour r l) (hne : ∃ v, v ≠ r) :
    ∀ e ∈ arcs r l r, e.1 ≠ e.2 := by
  cases l with
  | nil =>
    obtain ⟨v, hvr⟩ := hne
    exact absurd ((ht.2.2 v).resolve_right (by simp)) hvr
  | cons y ys =>
    intro e he
    simp only [arcs_cons, List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      exact ht.2.1 (by simp [show r = y from h])
    · exact arcs_ne_of_nodup ht.1 ht.2.1 e he

private theorem pathCost_nonneg_of_arcs (q : V → V → ℝ) {x z : V} {xs : List V}
    (h0 : ∀ e ∈ arcs x xs z, 0 ≤ q e.1 e.2) :
    0 ≤ pathCost q x xs z := by
  induction xs generalizing x with
  | nil =>
    exact h0 (x, z) (by simp)
  | cons y ys ih =>
    simp only [pathCost]
    exact add_nonneg (h0 (x, y) (by simp)) (ih (fun e he => h0 e (by simp [he])))

private theorem arcs_zero_of_pathCost_zero (q : V → V → ℝ) {x z : V} {xs : List V}
    (h0 : ∀ e ∈ arcs x xs z, 0 ≤ q e.1 e.2) (hsum : pathCost q x xs z = 0) :
    ∀ e ∈ arcs x xs z, q e.1 e.2 = 0 := by
  induction xs generalizing x with
  | nil =>
    intro e he
    simp only [arcs_nil, List.mem_singleton] at he
    subst he
    exact hsum
  | cons y ys ih =>
    simp only [pathCost] at hsum
    have hxy0 : 0 ≤ q x y := h0 (x, y) (by simp)
    have hrest0 : 0 ≤ pathCost q y ys z :=
      pathCost_nonneg_of_arcs q (fun e he => h0 e (by simp [he]))
    have hxy : q x y = 0 := by linarith only [hsum, hxy0, hrest0]
    have hrest : pathCost q y ys z = 0 := by linarith only [hsum, hxy]
    intro e he
    simp only [arcs_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hxy
    · exact ih (fun e' he' => h0 e' (by simp [he'])) hrest e he

/-- Each arc of a tour with cost equal to the potential lower bound is tight. -/
theorem tight_arcs_of_tour_potential_eq [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (p : V → ℝ)
    (hvalid : ∀ u v, u ≠ v → p u + p v ≤ c u v)
    (r : V) (hne : ∃ v, v ≠ r) (l : List V) (hl : IsTour r l)
    (heq : pathCost c r l r = 2 * ∑ v : V, p v) :
    ∀ e ∈ arcs r l r, c e.1 e.2 = p e.1 + p e.2 := by
  obtain ⟨v₀, hv₀⟩ := hne
  let q : V → V → ℝ := fun x y => c x y - (p x + p y)
  have hne_arc := arcs_ne_of_isTour hl ⟨v₀, hv₀⟩
  have hq0 : ∀ e ∈ arcs r l r, 0 ≤ q e.1 e.2 := by
    intro e he
    dsimp [q]
    linarith only [hvalid e.1 e.2 (hne_arc e he)]
  have hpot : pathCost (fun x y => p x + p y) r l r = 2 * ∑ v : V, p v :=
    TSPRealTours.tourCost_of_potential (fun x y => p x + p y) p
      (fun _ _ _ => rfl) r v₀ hv₀.symm l hl
  have hqsum : pathCost q r l r = 0 := by
    change pathCost (fun x y => c x y - (p x + p y)) r l r = 0
    rw [TSPRealTours.pathCost_sub, heq, hpot, sub_self]
  intro e he
  have hz := arcs_zero_of_pathCost_zero q hq0 hqsum e he
  dsimp [q] at hz
  linarith only [hz]

private theorem exists_rotated_tour [DecidableEq V]
    (c : V → V → ℝ) (r₀ r : V) (l₀ : List V) (ht₀ : IsTour r₀ l₀) :
    ∃ l : List V, IsTour r l ∧ pathCost c r l r = pathCost c r₀ l₀ r₀ := by
  by_cases hrr : r = r₀
  · subst hrr
    exact ⟨l₀, ht₀, rfl⟩
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem ((ht₀.2.2 r).resolve_left hrr)
    refine ⟨q ++ r₀ :: p, ?_, (SelectedCutTours.rotate_cost c r₀ r p q).symm⟩
    have hd : (r₀ :: (p ++ r :: q)).Nodup := List.nodup_cons.mpr ⟨ht₀.2.1, ht₀.1⟩
    have hp : (r₀ :: (p ++ r :: q)).Perm (r :: (q ++ r₀ :: p)) := by
      change ((r₀ :: p) ++ (r :: q)).Perm ((r :: q) ++ (r₀ :: p))
      exact List.perm_append_comm
    have hnd := hp.nodup_iff.mp hd
    obtain ⟨hno, hl⟩ := List.nodup_cons.mp hnd
    refine ⟨hl, hno, fun v => ?_⟩
    exact List.mem_cons.mp (hp.mem_iff.mp (List.mem_cons.mpr (ht₀.2.2 v)))

private theorem card_arcs_filter_fst [Fintype V] [DecidableEq V]
    {r : V} {l : List V} (ht : IsTour r l) (P : V → Prop) [DecidablePred P] :
    ((arcs r l r).toFinset.filter (fun e => P e.1)).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_nbij Prod.fst ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  · intro e₁ he₁ e₂ he₂ h12
    exact List.inj_on_of_nodup_map (arcs_nodup ht).1
      (List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1)
      (List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1) h12
  · intro v hv
    have hPv : P v := (Finset.mem_filter.mp hv).2
    have hmem : v ∈ (arcs r l r).map Prod.fst := by
      unfold arcs
      rw [List.map_fst_zip (by simp)]
      exact List.mem_cons.mpr (ht.2.2 v)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact ⟨e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hPv⟩, rfl⟩

private theorem card_arcs_filter_snd [Fintype V] [DecidableEq V]
    {r : V} {l : List V} (ht : IsTour r l) (P : V → Prop) [DecidablePred P] :
    ((arcs r l r).toFinset.filter (fun e => P e.2)).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_nbij Prod.snd ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  · intro e₁ he₁ e₂ he₂ h12
    exact List.inj_on_of_nodup_map (arcs_nodup ht).2
      (List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1)
      (List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1) h12
  · intro v hv
    have hPv : P v := (Finset.mem_filter.mp hv).2
    have hmem : v ∈ (arcs r l r).map Prod.snd := by
      unfold arcs
      rw [List.map_snd_zip (by simp)]
      rcases ht.2.2 v with rfl | hvl
      · simp
      · exact List.mem_append_left _ hvl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact ⟨e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hPv⟩, rfl⟩

end TourTightness

section SharpMetric

/-- The family has a root, `k + 1` outer cities, and `2 * k` inner cities. -/
inductive MetricCity (k : ℕ)
  | root
  | out (i : Fin (k + 1))
  | inn (i : Fin k) (side : Bool)
  deriving DecidableEq

/-- Left inner city of block `i`. -/
abbrev left {k : ℕ} (i : Fin k) : MetricCity k := .inn i false

/-- Right inner city of block `i`. -/
abbrev right {k : ℕ} (i : Fin k) : MetricCity k := .inn i true

/-- Equivalence between `MetricCity k` and `Option (Fin (k + 1) ⊕ Fin k × Bool)`. -/
def metricCityEquiv (k : ℕ) : MetricCity k ≃ Option (Fin (k + 1) ⊕ (Fin k × Bool)) where
  toFun
    | .root => none
    | .out i => some (Sum.inl i)
    | .inn i b => some (Sum.inr (i, b))
  invFun
    | none => .root
    | some (Sum.inl i) => .out i
    | some (Sum.inr (i, b)) => .inn i b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | i | ⟨i, b⟩ <;> rfl

instance (k : ℕ) : Fintype (MetricCity k) := Fintype.ofEquiv _ (metricCityEquiv k).symm

theorem metricCity_card (k : ℕ) : Fintype.card (MetricCity k) = 3 * k + 2 := by
  simp [Fintype.card_congr (metricCityEquiv k)]
  ring

/-- The cut selects the inner cities and excludes the root. -/
def metricCut {k : ℕ} : MetricCity k → Bool
  | .root => false
  | .out _ => false
  | .inn _ _ => true

/-- Indicator for the `k + 1` non-root outer cities. -/
def isOuter {k : ℕ} : MetricCity k → Bool
  | .out _ => true
  | _ => false

theorem metricCity_outer_card (k : ℕ) :
    ((Finset.univ : Finset (MetricCity k)).filter (fun v => isOuter v = true)).card = k + 1 := by
  have h :
      (Finset.univ : Finset (MetricCity k)).filter (fun v => isOuter v = true) =
        (Finset.univ : Finset (Fin (k + 1))).map
          ⟨MetricCity.out, fun _ _ heq => MetricCity.out.inj heq⟩ := by
    ext v
    cases v <;> simp [isOuter]
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem metricCity_inner_card (k : ℕ) :
    ((Finset.univ : Finset (MetricCity k)).filter (fun v => metricCut v = true)).card = 2 * k := by
  have h :
      (Finset.univ : Finset (MetricCity k)).filter (fun v => metricCut v = true) =
        (Finset.univ : Finset (Fin k × Bool)).map
          ⟨fun p => MetricCity.inn p.1 p.2, fun p q heq => by
            cases p; cases q; cases heq; rfl⟩ := by
    ext v
    cases v <;> simp [metricCut]
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The outer neighbors of `left i` and `right i` have indices `i` and `i + 1`. -/
def metricOwner {k : ℕ} (i : Fin k) : Bool → Fin (k + 1)
  | false => i.castSucc
  | true => i.succ

/-- Equidistant radius `M = h / 2 + 3 * δ` from `.root` to each other city. -/
noncomputable def metricRadius (h δ : ℝ) : ℝ := h / 2 + 3 * δ

/-- Symmetric distance table on `MetricCity k` with local gauge gap `3 * δ - η`. -/
noncomputable def metricCost {k : ℕ} (h δ η : ℝ) (u v : MetricCity k) : ℝ :=
  if u = v then 0
  else
    match u, v with
    | .root, _ => metricRadius h δ
    | _, .root => metricRadius h δ
    | .out _, .out _ => h + 6 * δ
    | .inn _ _, .inn _ _ => h
    | .out i, .inn j b => if metricOwner j b = i then h + 3 * δ - η else h + 4 * δ
    | .inn j b, .out i => if metricOwner j b = i then h + 3 * δ - η else h + 4 * δ

/-- The root has potential `η`. Outer cities have potential `h / 2 + 3 * δ - η` and inner cities have potential `h / 2`. -/
noncomputable def metricPotential {k : ℕ} (h δ η : ℝ) : MetricCity k → ℝ
  | .root => η
  | .out _ => h / 2 + 3 * δ - η
  | .inn _ _ => h / 2

/-- Three-city tour segment `[left i, right i, out (i + 1)]` for block `i`. -/
def metricBlock {k : ℕ} (i : Fin k) : List (MetricCity k) :=
  [left i, right i, .out i.succ]

/-- Optimal `2 * k`-crossing tour tail anchored at `.root`. -/
def metricTour (k : ℕ) : List (MetricCity k) :=
  .out 0 :: (List.finRange k).flatMap metricBlock

theorem metricCost_diag {k : ℕ} (h δ η : ℝ) (u : MetricCity k) :
    metricCost h δ η u u = 0 := by
  simp [metricCost]

theorem metricCost_symm {k : ℕ} (h δ η : ℝ) (u v : MetricCity k) :
    metricCost h δ η u v = metricCost h δ η v u := by
  by_cases huv : u = v
  · subst v
    rfl
  · have hvu : v ≠ u := Ne.symm huv
    cases u <;> cases v <;> simp [metricCost, huv, hvu]

private theorem metricCost_cross_bounds {k : ℕ} (h : ℝ) {δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ)
    (i : Fin (k + 1)) (j : Fin k) (b : Bool) :
    h + 3 * δ - η ≤ metricCost h δ η (.out i) (.inn j b) ∧
    metricCost h δ η (.out i) (.inn j b) ≤ h + 4 * δ := by
  simp only [metricCost, reduceCtorEq, ↓reduceIte]
  split_ifs <;> constructor <;> linarith only [hη, hηδ]

private theorem metricCost_cross_bounds' {k : ℕ} (h : ℝ) {δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ)
    (i : Fin (k + 1)) (j : Fin k) (b : Bool) :
    h + 3 * δ - η ≤ metricCost h δ η (.inn j b) (.out i) ∧
    metricCost h δ η (.inn j b) (.out i) ≤ h + 4 * δ := by
  rw [metricCost_symm]
  exact metricCost_cross_bounds h hη hηδ i j b

theorem metricCost_nonneg {k : ℕ} {h δ η : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η) (hηδ : η ≤ δ)
    (u v : MetricCity k) :
    0 ≤ metricCost h δ η u v := by
  by_cases huv : u = v
  · simp [metricCost, huv]
  · cases u with
    | root =>
      cases v with
      | root => exact absurd rfl huv
      | out _ => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
      | inn _ _ => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
    | out i =>
      cases v with
      | root => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
      | out _ => simp only [metricCost, if_neg huv]; linarith only [hh, hη, hηδ]
      | inn j b => linarith only [(metricCost_cross_bounds h hη hηδ i j b).1, hh, hη, hηδ]
    | inn i b =>
      cases v with
      | root => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
      | out j => linarith only [(metricCost_cross_bounds' h hη hηδ j i b).1, hh, hη, hηδ]
      | inn _ _ => simp only [metricCost, if_neg huv]; exact hh

theorem metricCost_pos {k : ℕ} {h δ η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (hηδ : η ≤ δ)
    {u v : MetricCity k} (huv : u ≠ v) :
    0 < metricCost h δ η u v := by
  cases u with
  | root =>
    cases v with
    | root => exact absurd rfl huv
    | out _ => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
    | inn _ _ => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
  | out i =>
    cases v with
    | root => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
    | out _ => simp only [metricCost, if_neg huv]; linarith only [hh, hη, hηδ]
    | inn j b => linarith only [(metricCost_cross_bounds h hη hηδ i j b).1, hh, hη, hηδ]
  | inn i b =>
    cases v with
    | root => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
    | out j => linarith only [(metricCost_cross_bounds' h hη hηδ j i b).1, hh, hη, hηδ]
    | inn _ _ => simp only [metricCost, if_neg huv]; exact hh

theorem metricCost_root_le {k : ℕ} {h δ η : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (u : MetricCity k) :
    metricCost h δ η u .root ≤ metricRadius h δ := by
  cases u with
  | root => simp only [metricCost_diag, metricRadius]; linarith only [hh, hδ]
  | out _ => simp [metricCost]
  | inn _ _ => simp [metricCost]

private theorem metricCost_le_two_radius {k : ℕ} {h δ η : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η)
    (hηδ : η ≤ δ) (u v : MetricCity k) :
    metricCost h δ η u v ≤ 2 * metricRadius h δ := by
  by_cases huv : u = v
  · rw [huv, metricCost_diag]
    simp only [metricRadius]
    linarith only [hh, hη, hηδ]
  · cases u with
    | root =>
      cases v with
      | root => exact absurd rfl huv
      | out _ => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
      | inn _ _ => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
    | out i =>
      cases v with
      | root => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
      | out _ => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
      | inn j b =>
        have hhi := (metricCost_cross_bounds h hη hηδ i j b).2
        simp only [metricRadius]
        linarith only [hhi, hη, hηδ]
    | inn i b =>
      cases v with
      | root => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hh, hη, hηδ]
      | out j =>
        have hhi := (metricCost_cross_bounds' h hη hηδ j i b).2
        simp only [metricRadius]
        linarith only [hhi, hη, hηδ]
      | inn _ _ => simp only [metricCost, if_neg huv, metricRadius]; linarith only [hη, hηδ]

private def nonrootLo (h δ η : ℝ) : Bool → Bool → ℝ
  | false, false => h + 6 * δ
  | true, true => h
  | _, _ => h + 3 * δ - η

private def nonrootHi (h δ : ℝ) : Bool → Bool → ℝ
  | false, false => h + 6 * δ
  | true, true => h
  | _, _ => h + 4 * δ

private theorem metricCost_nonroot_bounds {k : ℕ} (h : ℝ) {δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ)
    {u v : MetricCity k} (hu : u ≠ .root) (hv : v ≠ .root) (huv : u ≠ v) :
    nonrootLo h δ η (metricCut u) (metricCut v) ≤ metricCost h δ η u v ∧
    metricCost h δ η u v ≤ nonrootHi h δ (metricCut u) (metricCut v) := by
  cases u with
  | root => exact absurd rfl hu
  | out i =>
    cases v with
    | root => exact absurd rfl hv
    | out _ => simp [metricCost, metricCut, nonrootLo, nonrootHi, huv]
    | inn j b => simpa [metricCut, nonrootLo, nonrootHi] using metricCost_cross_bounds h hη hηδ i j b
  | inn i b =>
    cases v with
    | root => exact absurd rfl hv
    | out j => simpa [metricCut, nonrootLo, nonrootHi] using metricCost_cross_bounds' h hη hηδ j i b
    | inn _ _ => simp [metricCost, metricCut, nonrootLo, nonrootHi, huv]

private theorem metricCost_root_ne {k : ℕ} (h δ η : ℝ) {u : MetricCity k} (hu : u ≠ .root) :
    metricCost h δ η u .root = metricRadius h δ ∧ metricCost h δ η .root u = metricRadius h δ := by
  cases u with
  | root => exact absurd rfl hu
  | out _ => simp [metricCost]
  | inn _ _ => simp [metricCost]

/-- `metricCost` obeys the triangle inequality when `0 ≤ η`, `η ≤ δ`, and `δ + η ≤ h`. -/
theorem metricCost_triangle {k : ℕ} {h δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ) (hδh : δ + η ≤ h)
    (x y z : MetricCity k) :
    metricCost h δ η x z ≤ metricCost h δ η x y + metricCost h δ η y z := by
  have hh : 0 ≤ h := by linarith only [hη, hηδ, hδh]
  by_cases hxz : x = z
  · subst z
    rw [metricCost_diag]
    exact add_nonneg (metricCost_nonneg hh hη hηδ x y) (metricCost_nonneg hh hη hηδ y x)
  by_cases hxy : x = y
  · subst y
    rw [metricCost_diag, zero_add]
  by_cases hyz : y = z
  · subst z
    rw [metricCost_diag, add_zero]
  by_cases hy : y = .root
  · subst y
    rw [(metricCost_root_ne h δ η hxy).1, (metricCost_root_ne h δ η (Ne.symm hyz)).2]
    linarith only [metricCost_le_two_radius hh hη hηδ x z]
  by_cases hx : x = .root
  · subst x
    rw [(metricCost_root_ne h δ η (Ne.symm hxz)).2, (metricCost_root_ne h δ η (Ne.symm hxy)).2]
    linarith only [metricCost_nonneg hh hη hηδ y z]
  by_cases hz : z = .root
  · subst z
    rw [(metricCost_root_ne h δ η hxz).1, (metricCost_root_ne h δ η hyz).1]
    linarith only [metricCost_nonneg hh hη hηδ x y]
  have h1 := metricCost_nonroot_bounds h hη hηδ hx hz hxz
  have h2 := metricCost_nonroot_bounds h hη hηδ hx hy hxy
  have h3 := metricCost_nonroot_bounds h hη hηδ hy hz hyz
  cases hx' : metricCut x <;> cases hy' : metricCut y <;> cases hz' : metricCut z <;>
    simp only [hx', hy', hz', nonrootLo, nonrootHi] at h1 h2 h3
  · linarith only [h1.2, h2.1, h3.1, hh, hη, hηδ]
  · linarith only [h1.2, h2.1, h3.1, hh, hη, hηδ]
  · cases x with
    | root => exact absurd rfl hx
    | inn _ _ => simp [metricCut] at hx'
    | out i =>
      cases y with
      | root => exact absurd rfl hy
      | out _ => simp [metricCut] at hy'
      | inn j b =>
        cases z with
        | root => exact absurd rfl hz
        | inn _ _ => simp [metricCut] at hz'
        | out l =>
          have hil : i ≠ l := fun heq => hxz (congrArg MetricCity.out heq)
          by_cases hown : metricOwner j b = i
          · have hown' : metricOwner j b ≠ l := fun heq => hil (hown.symm.trans heq)
            have hyz' : metricCost h δ η (.inn j b) (.out l) = h + 4 * δ := by
              simp [metricCost, hown']
            linarith only [h1.2, h2.1, hyz', hh, hηδ]
          · have hxy' : metricCost h δ η (.out i) (.inn j b) = h + 4 * δ := by
              simp [metricCost, hown]
            linarith only [h1.2, hxy', h3.1, hh, hηδ]
  · linarith only [h1.2, h2.1, h3.1, hδh]
  · linarith only [h1.2, h2.1, h3.1, hh, hη, hηδ]
  · linarith only [h1.2, h2.1, h3.1, hh, hη, hηδ]
  · linarith only [h1.2, h2.1, h3.1, hδh]
  · linarith only [h1.2, h2.1, h3.1, hh]

private theorem metricCost_nonroot_approx_ultrametric {k : ℕ} {h δ η : ℝ}
    (hh : 0 ≤ h) (hη : 0 ≤ η) (hηδ : η ≤ δ)
    {x y z : MetricCity k} (hx : x ≠ .root) (hy : y ≠ .root) (hz : z ≠ .root) :
    metricCost h δ η x z ≤ max (metricCost h δ η x y) (metricCost h δ η y z) + 2 * δ := by
  by_cases hxz : x = z
  · subst z
    rw [metricCost_diag]
    exact le_trans (metricCost_nonneg hh hη hηδ x y)
      (le_trans (le_max_left _ _) (by linarith only [hη, hηδ]))
  by_cases hxy : x = y
  · subst y
    exact le_trans (le_max_right _ _) (by linarith only [hη, hηδ])
  by_cases hyz : y = z
  · subst z
    exact le_trans (le_max_left _ _) (by linarith only [hη, hηδ])
  have h1 := metricCost_nonroot_bounds h hη hηδ hx hz hxz
  have h2 := metricCost_nonroot_bounds h hη hηδ hx hy hxy
  have h3 := metricCost_nonroot_bounds h hη hηδ hy hz hyz
  cases hx' : metricCut x <;> cases hy' : metricCut y <;> cases hz' : metricCut z <;>
    simp only [hx', hy', hz', nonrootLo, nonrootHi] at h1 h2 h3
  · exact le_trans (by linarith only [h1.2, h2.1, hη, hηδ]) (add_le_add_right (le_max_left _ _) (2 * δ))
  · exact le_trans (by linarith only [h1.2, h2.1, hη, hηδ]) (add_le_add_right (le_max_left _ _) (2 * δ))
  · cases x with
    | root => exact absurd rfl hx
    | inn _ _ => simp [metricCut] at hx'
    | out i =>
      cases y with
      | root => exact absurd rfl hy
      | out _ => simp [metricCut] at hy'
      | inn j b =>
        cases z with
        | root => exact absurd rfl hz
        | inn _ _ => simp [metricCut] at hz'
        | out l =>
          have hil : i ≠ l := fun heq => hxz (congrArg MetricCity.out heq)
          by_cases hown : metricOwner j b = i
          · have hown' : metricOwner j b ≠ l := fun heq => hil (hown.symm.trans heq)
            have hyz' : metricCost h δ η (.inn j b) (.out l) = h + 4 * δ := by
              simp [metricCost, hown']
            exact le_trans (by linarith only [h1.2, hyz'])
              (add_le_add_right (le_max_right _ _) (2 * δ))
          · have hxy' : metricCost h δ η (.out i) (.inn j b) = h + 4 * δ := by
              simp [metricCost, hown]
            exact le_trans (by linarith only [h1.2, hxy'])
              (add_le_add_right (le_max_left _ _) (2 * δ))
  · exact le_trans (by linarith only [h1.2, h2.1, hηδ]) (add_le_add_right (le_max_left _ _) (2 * δ))
  · exact le_trans (by linarith only [h1.2, h3.1, hη, hηδ]) (add_le_add_right (le_max_right _ _) (2 * δ))
  · exact le_trans (by linarith only [h1.2, h2.1, hη, hηδ]) (add_le_add_right (le_max_left _ _) (2 * δ))
  · exact le_trans (by linarith only [h1.2, h3.1, hηδ]) (add_le_add_right (le_max_right _ _) (2 * δ))
  · exact le_trans (by linarith only [h1.2, h2.1, hη, hηδ]) (add_le_add_right (le_max_left _ _) (2 * δ))

private theorem metricCost_triangle_slack {k : ℕ} {h δ η : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η) (hηδ : η ≤ δ)
    (x y z : MetricCity k) :
    metricCost h δ η x z ≤ metricCost h δ η x y + metricCost h δ η y z + 2 * δ := by
  by_cases hx : x = .root
  · subst x
    by_cases hy : y = .root
    · subst y
      rw [metricCost_diag, zero_add]
      linarith only [hη, hηδ]
    · by_cases hz : z = .root
      · subst z
        rw [metricCost_diag]
        linarith only [metricCost_nonneg hh hη hηδ .root y, metricCost_nonneg hh hη hηδ y .root, hη, hηδ]
      · rw [(metricCost_root_ne h δ η hz).2, (metricCost_root_ne h δ η hy).2]
        linarith only [metricCost_nonneg hh hη hηδ y z, hη, hηδ]
  · by_cases hy : y = .root
    · subst y
      by_cases hz : z = .root
      · subst z
        rw [metricCost_diag, add_zero]
        linarith only [hη, hηδ]
      · rw [(metricCost_root_ne h δ η hx).1, (metricCost_root_ne h δ η hz).2]
        linarith only [metricCost_le_two_radius hh hη hηδ x z, hη, hηδ]
    · by_cases hz : z = .root
      · subst z
        rw [(metricCost_root_ne h δ η hx).1, (metricCost_root_ne h δ η hy).1]
        linarith only [metricCost_nonneg hh hη hηδ x y, hη, hηδ]
      · have hu := metricCost_nonroot_approx_ultrametric hh hη hηδ hx hy hz
        have h01 := metricCost_nonneg hh hη hηδ x y
        have h02 := metricCost_nonneg hh hη hηδ y z
        rcases le_total (metricCost h δ η x y) (metricCost h δ η y z) with hle | hle
        · rw [max_eq_right hle] at hu; linarith only [hu, h01]
        · rw [max_eq_left hle] at hu; linarith only [hu, h02]

private theorem metricCost_nonroot_four_point {k : ℕ} {h δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ)
    {a b c w : MetricCity k}
    (ha : a ≠ .root) (hb : b ≠ .root) (hc : c ≠ .root) (hw : w ≠ .root)
    (hab : a ≠ b) (hac : a ≠ c) (haw : a ≠ w) (hbc : b ≠ c) (hbw : b ≠ w) (hcw : c ≠ w) :
    metricCost h δ η a c + metricCost h δ η b w ≤
      max (metricCost h δ η a b + metricCost h δ η c w)
        (metricCost h δ η b c + metricCost h δ η a w) + 2 * δ := by
  have hac' := metricCost_nonroot_bounds h hη hηδ ha hc hac
  have hbw' := metricCost_nonroot_bounds h hη hηδ hb hw hbw
  have hab' := metricCost_nonroot_bounds h hη hηδ ha hb hab
  have hcw' := metricCost_nonroot_bounds h hη hηδ hc hw hcw
  have hbc' := metricCost_nonroot_bounds h hη hηδ hb hc hbc
  have haw' := metricCost_nonroot_bounds h hη hηδ ha hw haw
  cases ha' : metricCut a <;> cases hb' : metricCut b <;>
    cases hc' : metricCut c <;> cases hw' : metricCut w <;>
    simp only [ha', hb', hc', hw', nonrootLo, nonrootHi] at hac' hbw' hab' hcw' hbc' haw'
  all_goals
    first
    | exact le_trans (by linarith only [hac'.2, hbw'.2, hab'.1, hcw'.1, hη, hηδ])
        (add_le_add_right (le_max_left _ _) (2 * δ))
    | exact le_trans (by linarith only [hac'.2, hbw'.2, hbc'.1, haw'.1, hη, hηδ])
        (add_le_add_right (le_max_right _ _) (2 * δ))

/-- `metricCost` obeys all four-point `δ`-hyperbolic inequalities when `0 ≤ h` and `0 ≤ η ≤ δ`. -/
theorem metricCost_four_point {k : ℕ} {h δ η : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η) (hηδ : η ≤ δ)
    (a b c w : MetricCity k) :
    metricCost h δ η a c + metricCost h δ η b w ≤
      max (metricCost h δ η a b + metricCost h δ η c w)
        (metricCost h δ η b c + metricCost h δ η a w) + 2 * δ := by
  by_cases hab : a = b
  · subst b
    exact le_trans (by linarith only [hη, hηδ]) (add_le_add_right (le_max_right _ _) (2 * δ))
  by_cases hac : a = c
  · subst c
    rw [metricCost_diag, zero_add]
    have htri := metricCost_triangle_slack hh hη hηδ b a w
    rw [metricCost_symm h δ η b a] at htri
    exact le_trans htri (add_le_add_right (le_max_left _ _) (2 * δ))
  by_cases haw : a = w
  · subst w
    rw [metricCost_symm h δ η b a, metricCost_symm h δ η c a, add_comm]
    exact le_trans (by linarith only [hη, hηδ]) (add_le_add_right (le_max_left _ _) (2 * δ))
  by_cases hbc : b = c
  · subst c
    exact le_trans (by linarith only [hη, hηδ]) (add_le_add_right (le_max_left _ _) (2 * δ))
  by_cases hbw : b = w
  · subst w
    rw [metricCost_diag, add_zero]
    have htri := metricCost_triangle_slack hh hη hηδ a b c
    rw [metricCost_symm h δ η b c] at htri
    exact le_trans htri (add_le_add_right (le_max_left _ _) (2 * δ))
  by_cases hcw : c = w
  · subst w
    rw [metricCost_symm h δ η b c, add_comm]
    exact le_trans (by linarith only [hη, hηδ]) (add_le_add_right (le_max_right _ _) (2 * δ))
  by_cases ha : a = .root
  · subst a
    have hb : b ≠ .root := Ne.symm hab
    have hc : c ≠ .root := Ne.symm hac
    have hw : w ≠ .root := Ne.symm haw
    have htri := metricCost_nonroot_approx_ultrametric hh hη hηδ hb hc hw
    rw [(metricCost_root_ne h δ η hc).2, (metricCost_root_ne h δ η hb).2,
      (metricCost_root_ne h δ η hw).2]
    rcases le_total (metricCost h δ η b c) (metricCost h δ η c w) with hle | hle
    · rw [max_eq_right hle] at htri
      exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_left _ _) (2 * δ))
    · rw [max_eq_left hle] at htri
      exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_right _ _) (2 * δ))
  by_cases hb : b = .root
  · subst b
    have hc : c ≠ .root := Ne.symm hbc
    have hw : w ≠ .root := Ne.symm hbw
    have htri := metricCost_nonroot_approx_ultrametric hh hη hηδ ha hw hc
    rw [metricCost_symm h δ η w c] at htri
    rw [(metricCost_root_ne h δ η hw).2, (metricCost_root_ne h δ η ha).1,
      (metricCost_root_ne h δ η hc).2]
    rcases le_total (metricCost h δ η a w) (metricCost h δ η c w) with hle | hle
    · rw [max_eq_right hle] at htri
      exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_left _ _) (2 * δ))
    · rw [max_eq_left hle] at htri
      exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_right _ _) (2 * δ))
  by_cases hc : c = .root
  · subst c
    have hw : w ≠ .root := Ne.symm hcw
    have htri := metricCost_nonroot_approx_ultrametric hh hη hηδ hb ha hw
    rw [metricCost_symm h δ η b a] at htri
    rw [(metricCost_root_ne h δ η ha).1, (metricCost_root_ne h δ η hw).2,
      (metricCost_root_ne h δ η hb).1]
    rcases le_total (metricCost h δ η a b) (metricCost h δ η a w) with hle | hle
    · rw [max_eq_right hle] at htri
      exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_right _ _) (2 * δ))
    · rw [max_eq_left hle] at htri
      exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_left _ _) (2 * δ))
  by_cases hw : w = .root
  · subst w
    have htri := metricCost_nonroot_approx_ultrametric hh hη hηδ ha hb hc
    rw [(metricCost_root_ne h δ η hb).1, (metricCost_root_ne h δ η hc).1,
      (metricCost_root_ne h δ η ha).1]
    rcases le_total (metricCost h δ η a b) (metricCost h δ η b c) with hle | hle
    · rw [max_eq_right hle] at htri
      exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_right _ _) (2 * δ))
    · rw [max_eq_left hle] at htri
      exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_left _ _) (2 * δ))
  exact metricCost_nonroot_four_point hη hηδ ha hb hc hw hab hac haw hbc hbw hcw

/-- The gauge on `MetricCity k` is at most `h` on inner pairs. -/
theorem metricCost_gauge_inside {k : ℕ} {h δ η : ℝ} (hh : 0 ≤ h) {v y : MetricCity k}
    (hv : metricCut v = true) (hy : metricCut y = true) :
    HyperbolicGauge.gauge (metricCost h δ η) .root (metricRadius h δ) v y ≤ h := by
  cases v with
  | root => simp [metricCut] at hv
  | out _ => simp [metricCut] at hv
  | inn i b =>
    cases y with
    | root => simp [metricCut] at hy
    | out _ => simp [metricCut] at hy
    | inn j c =>
      by_cases hij : MetricCity.inn i b = MetricCity.inn j c
      · rw [hij, HyperbolicGauge.gauge_diag]
        exact hh
      · simp [HyperbolicGauge.gauge, metricCost, hij]

/-- The gauge on `MetricCity k` has lower bound `h + 3 * δ - η` on cross pairs. -/
theorem metricCost_gauge_cross {k : ℕ} {h δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ)
    {u v : MetricCity k} (hu : metricCut u = false) (hv : metricCut v = true) :
    h + (3 * δ - η) ≤ HyperbolicGauge.gauge (metricCost h δ η) .root (metricRadius h δ) u v := by
  cases u with
  | root =>
    cases v with
    | root => simp [metricCut] at hv
    | out _ => simp [metricCut] at hv
    | inn j b =>
      simp only [HyperbolicGauge.gauge, reduceCtorEq, ↓reduceIte, metricCost_diag,
        metricCost, metricRadius]
      linarith only [hη, hηδ]
  | out i =>
    cases v with
    | root => simp [metricCut] at hv
    | out _ => simp [metricCut] at hv
    | inn j b =>
      have hlo := (metricCost_cross_bounds h hη hηδ i j b).1
      have hr1 : metricCost h δ η (.out i) .root = metricRadius h δ := by simp [metricCost]
      have hr2 : metricCost h δ η (.inn j b) .root = metricRadius h δ := by simp [metricCost]
      simp only [HyperbolicGauge.gauge, reduceCtorEq, ↓reduceIte, hr1, hr2]
      linarith only [hlo]
  | inn _ _ => simp [metricCut] at hu

theorem metricPotential_valid {k : ℕ} {h δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ)
    (u v : MetricCity k) (huv : u ≠ v) :
    metricPotential h δ η u + metricPotential h δ η v ≤ metricCost h δ η u v := by
  cases u with
  | root =>
    cases v with
    | root => exact absurd rfl huv
    | out _ => simp only [metricPotential, metricCost, reduceCtorEq, ↓reduceIte, metricRadius]; linarith
    | inn _ _ => simp only [metricPotential, metricCost, reduceCtorEq, ↓reduceIte, metricRadius]; linarith only [hη, hηδ]
  | out i =>
    cases v with
    | root => simp only [metricPotential, metricCost, reduceCtorEq, ↓reduceIte, metricRadius]; linarith
    | out _ => simp only [metricPotential, metricCost, if_neg huv]; linarith only [hη]
    | inn j b =>
      have hlo := (metricCost_cross_bounds h hη hηδ i j b).1
      simp only [metricPotential]
      linarith only [hlo]
  | inn i b =>
    cases v with
    | root => simp only [metricPotential, metricCost, reduceCtorEq, ↓reduceIte, metricRadius]; linarith only [hη, hηδ]
    | out j =>
      have hlo := (metricCost_cross_bounds' h hη hηδ j i b).1
      simp only [metricPotential]
      linarith only [hlo]
    | inn _ _ => simp only [metricPotential, metricCost, if_neg huv]; linarith

theorem metricPotential_sum (k : ℕ) (h δ η : ℝ) :
    2 * ∑ v : MetricCity k, metricPotential h δ η v =
      (3 * (k : ℝ) + 1) * h + 6 * ((k : ℝ) + 1) * δ - 2 * (k : ℝ) * η := by
  rw [← Equiv.sum_comp (metricCityEquiv k).symm]
  simp [metricCityEquiv, metricPotential]
  ring

private theorem metricBlock_nodup {k : ℕ} (i : Fin k) : (metricBlock i).Nodup := by
  simp [metricBlock, left, right]

private theorem metricBlock_disjoint {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    List.Disjoint (metricBlock i) (metricBlock j) := by
  intro v hvi hvj
  simp only [metricBlock, left, right, List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
  rcases hvi with rfl | rfl | rfl <;> rcases hvj with h | h | h
  all_goals simp [hij] at h

theorem metricTour_isTour (k : ℕ) : IsTour (MetricCity.root : MetricCity k) (metricTour k) := by
  have hflat_nd : ((List.finRange k).flatMap metricBlock).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => metricBlock_nodup i, ?_⟩
    exact (List.nodup_finRange k).imp (fun {i j} hij => metricBlock_disjoint hij)
  have hnot_out0 : MetricCity.out (0 : Fin (k + 1)) ∉ (List.finRange k).flatMap metricBlock := by
    simp only [List.mem_flatMap, List.mem_finRange, true_and, not_exists]
    intro i hi
    simp only [metricBlock, left, right, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h
    · exact MetricCity.noConfusion h
    · exact MetricCity.noConfusion h
    · exact Fin.succ_ne_zero i (MetricCity.out.inj h).symm
  have hnot_root : (MetricCity.root : MetricCity k) ∉ metricTour k := by
    simp only [metricTour, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and, not_or,
      not_exists]
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [metricBlock, left, right, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h <;> exact MetricCity.noConfusion h
  refine ⟨List.nodup_cons.mpr ⟨hnot_out0, hflat_nd⟩, hnot_root, fun v => ?_⟩
  cases v with
  | root => exact Or.inl rfl
  | out i =>
    refine Or.inr ?_
    refine Fin.cases ?_ ?_ i
    · simp [metricTour]
    · intro j
      simp only [metricTour, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inr ⟨j, by simp [metricBlock]⟩
  | inn i b =>
    refine Or.inr ?_
    simp only [metricTour, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
    cases b
    · exact Or.inr ⟨i, by simp [metricBlock, left]⟩
    · exact Or.inr ⟨i, by simp [metricBlock, right]⟩

private theorem crossing_flatMap_metricBlock {k : ℕ} (is : List (Fin k))
    (x z : MetricCity k) (hx : metricCut x = false) (hz : metricCut z = false) :
    crossing metricCut x (is.flatMap metricBlock) z = 2 * is.length := by
  induction is generalizing x with
  | nil =>
    simp [crossing, hx, hz]
  | cons i rest ih =>
    simp only [List.flatMap_cons, metricBlock, List.cons_append, List.nil_append, crossing,
      List.length_cons]
    have hcut1 : metricCut (left i) = true := rfl
    have hcut2 : metricCut (right i) = true := rfl
    have hcut3 : metricCut (MetricCity.out i.succ) = false := rfl
    rw [hx, hcut1, hcut2, hcut3, ih (.out i.succ) rfl]
    simp
    omega

theorem metricTour_crossing (k : ℕ) :
    crossing metricCut (MetricCity.root : MetricCity k) (metricTour k) MetricCity.root = 2 * k := by
  simp only [metricTour, crossing]
  have hr : metricCut (MetricCity.root : MetricCity k) = false := rfl
  have ho : metricCut (MetricCity.out (0 : Fin (k + 1))) = false := rfl
  rw [hr, ho, crossing_flatMap_metricBlock _ (.out 0) .root rfl rfl]
  simp

private def IsBlockChain {k : ℕ} : Fin (k + 1) → List (Fin k) → Prop
  | _, [] => True
  | j, i :: rest => j = i.castSucc ∧ IsBlockChain i.succ rest

private theorem isBlockChain_map_succ {k : ℕ} {j : Fin (k + 1)} {is : List (Fin k)}
    (h : IsBlockChain j is) :
    IsBlockChain j.succ (is.map Fin.succ) := by
  induction is generalizing j with
  | nil => trivial
  | cons i rest ih =>
    rcases h with ⟨rfl, hrest⟩
    exact ⟨Fin.ext rfl, ih hrest⟩

private theorem isBlockChain_finRange (k : ℕ) :
    IsBlockChain (0 : Fin (k + 1)) (List.finRange k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [List.finRange_succ]
    exact ⟨rfl, isBlockChain_map_succ ih⟩

private theorem arcs_flatMap_metricBlock_tight {k : ℕ} (h δ η : ℝ)
    (is : List (Fin k)) (j : Fin (k + 1)) (hch : IsBlockChain j is) :
    ∀ arc ∈ arcs (MetricCity.out j) (is.flatMap metricBlock) MetricCity.root,
      metricCost h δ η arc.1 arc.2 =
        metricPotential h δ η arc.1 + metricPotential h δ η arc.2 := by
  induction is generalizing j with
  | nil =>
    intro arc harc
    simp only [List.flatMap_nil, arcs_nil, List.mem_singleton] at harc
    subst harc
    simp only [metricCost, reduceCtorEq, ↓reduceIte, metricRadius, metricPotential]
    ring
  | cons i rest ih =>
    rcases hch with ⟨rfl, hrest⟩
    intro arc harc
    simp only [List.flatMap_cons, metricBlock, List.cons_append, List.nil_append,
      arcs_cons, List.mem_cons] at harc
    rcases harc with rfl | rfl | rfl | harc
    · simp only [left, metricCost, reduceCtorEq, ↓reduceIte, metricOwner, metricPotential]
      ring
    · simp only [left, right, metricCost, MetricCity.inn.injEq, Bool.false_eq_true, and_false,
        ↓reduceIte, metricPotential]
      ring
    · simp only [right, metricCost, reduceCtorEq, ↓reduceIte, metricOwner, metricPotential]
      ring
    · exact ih i.succ hrest arc harc

theorem metricTour_tight (k : ℕ) (h δ η : ℝ) :
    ∀ arc ∈ arcs (MetricCity.root : MetricCity k) (metricTour k) MetricCity.root,
      metricCost h δ η arc.1 arc.2 =
        metricPotential h δ η arc.1 + metricPotential h δ η arc.2 := by
  intro arc harc
  simp only [metricTour, arcs_cons, List.mem_cons] at harc
  rcases harc with rfl | harc
  · simp only [metricCost, reduceCtorEq, ↓reduceIte, metricRadius, metricPotential]
    ring
  · exact arcs_flatMap_metricBlock_tight h δ η (List.finRange k) 0 (isBlockChain_finRange k) arc harc

/-- `metricTour k` is optimal for `metricCost h δ η` and crosses `metricCut` `2 * k` times. -/
theorem metricTour_optimal (k : ℕ) {h δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ) :
    IsTour (MetricCity.root : MetricCity k) (metricTour k) ∧
    crossing metricCut (MetricCity.root : MetricCity k) (metricTour k) MetricCity.root = 2 * k ∧
    pathCost (metricCost h δ η) MetricCity.root (metricTour k) MetricCity.root =
      (3 * (k : ℝ) + 1) * h + 6 * ((k : ℝ) + 1) * δ - 2 * (k : ℝ) * η ∧
    ∀ l : List (MetricCity k), IsTour MetricCity.root l →
      pathCost (metricCost h δ η) MetricCity.root (metricTour k) MetricCity.root ≤
        pathCost (metricCost h δ η) MetricCity.root l MetricCity.root := by
  have hne : ∃ v : MetricCity k, v ≠ MetricCity.root := ⟨.out 0, by simp⟩
  obtain ⟨hcost, hopt⟩ := tour_optimal_of_tight_potential (metricCost h δ η) (metricPotential h δ η)
    (metricPotential_valid hη hηδ) MetricCity.root hne (metricTour k) (metricTour_isTour k)
    (metricTour_tight k h δ η)
  rw [metricPotential_sum] at hcost
  exact ⟨metricTour_isTour k, metricTour_crossing k, hcost, hopt⟩

/-- For `0 < η ≤ δ`, a tight arc into `.root` starts at an outer city. -/
theorem metricPotential_tight_root_left {k : ℕ} {h δ η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    {u : MetricCity k} (hu : u ≠ .root)
    (ht : metricCost h δ η u .root =
      metricPotential h δ η u + metricPotential h δ η (MetricCity.root : MetricCity k)) :
    isOuter u = true := by
  cases u with
  | root => exact absurd rfl hu
  | out _ => rfl
  | inn _ _ =>
    simp only [metricCost, reduceCtorEq, ↓reduceIte, metricRadius, metricPotential] at ht
    linarith only [ht, hη, hηδ]

/-- For `0 < η ≤ δ`, a tight arc from `.root` ends at an outer city. -/
theorem metricPotential_tight_root_right {k : ℕ} {h δ η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    {v : MetricCity k} (hv : v ≠ .root)
    (ht : metricCost h δ η .root v =
      metricPotential h δ η (MetricCity.root : MetricCity k) + metricPotential h δ η v) :
    isOuter v = true := by
  rw [metricCost_symm, add_comm] at ht
  exact metricPotential_tight_root_left hη hηδ hv ht

/-- For `0 < η`, each outer-outer edge is strictly slack for `metricPotential`. -/
theorem metricPotential_outer_outer_strict {k : ℕ} {h δ η : ℝ} (hη : 0 < η)
    {i j : Fin (k + 1)} (hij : i ≠ j) :
    metricPotential h δ η (.out i) + metricPotential h δ η (.out j) <
      metricCost h δ η (.out i) (.out j) := by
  have hne : (MetricCity.out i : MetricCity k) ≠ .out j := fun h => hij (MetricCity.out.inj h)
  simp only [metricPotential, metricCost, if_neg hne]
  linarith only [hη]

/-- For `0 < η ≤ δ`, each optimal tour on `MetricCity k` crosses `metricCut` `2 * k` times. -/
theorem metricCost_every_optimum_crossing (k : ℕ) {h δ η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    (r : MetricCity k) (l : List (MetricCity k)) (ht : IsTour r l)
    (ho : ∀ l' : List (MetricCity k), IsTour r l' →
      pathCost (metricCost h δ η) r l r ≤ pathCost (metricCost h δ η) r l' r) :
    crossing metricCut r l r = 2 * k := by
  have hne : ∃ v : MetricCity k, v ≠ r := by
    cases r with
    | root => exact ⟨.out 0, by simp⟩
    | out _ => exact ⟨.root, by simp⟩
    | inn _ _ => exact ⟨.root, by simp⟩
  have hvalid := metricPotential_valid (k := k) (h := h) (le_of_lt hη) hηδ
  obtain ⟨t, ht_tour, ht_cost⟩ := exists_rotated_tour (metricCost h δ η) .root r (metricTour k)
    (metricTour_isTour k)
  have hbase :
      pathCost (metricCost h δ η) MetricCity.root (metricTour k) MetricCity.root =
        2 * ∑ v : MetricCity k, metricPotential h δ η v := by
    have hopt_root := tour_optimal_of_tight_potential (metricCost h δ η) (metricPotential h δ η)
      hvalid MetricCity.root ⟨.out 0, by simp⟩ (metricTour k) (metricTour_isTour k)
      (metricTour_tight k h δ η)
    exact hopt_root.1
  have hle : pathCost (metricCost h δ η) r l r ≤ 2 * ∑ v : MetricCity k, metricPotential h δ η v := by
    calc
      pathCost (metricCost h δ η) r l r ≤ pathCost (metricCost h δ η) r t r := ho t ht_tour
      _ = pathCost (metricCost h δ η) MetricCity.root (metricTour k) MetricCity.root := ht_cost
      _ = 2 * ∑ v : MetricCity k, metricPotential h δ η v := hbase
  have hge := tour_potential_lower_bound (metricCost h δ η) (metricPotential h δ η)
    hvalid r hne l ht
  have heq : pathCost (metricCost h δ η) r l r = 2 * ∑ v : MetricCity k, metricPotential h δ η v :=
    le_antisymm hle hge
  have htight := tight_arcs_of_tour_potential_eq (metricCost h δ η) (metricPotential h δ η)
    hvalid r hne l ht heq
  have hne_arc := arcs_ne_of_isTour ht hne
  let S := (arcs r l r).toFinset.filter (fun e => isOuter e.1 = true)
  have hS_card : S.card = k + 1 := by
    dsimp [S]
    rw [card_arcs_filter_fst ht (fun v => isOuter v = true), metricCity_outer_card]
  have hS_root : S.filter (fun e => e.2 = .root) =
      (arcs r l r).toFinset.filter (fun e => e.2 = .root) := by
    ext e
    simp only [S, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨⟨he, _⟩, hr2⟩
      exact ⟨he, hr2⟩
    · rintro ⟨he, hr2⟩
      refine ⟨⟨he, ?_⟩, hr2⟩
      have hne1 : e.1 ≠ .root := hr2 ▸ hne_arc e he
      have ht1 : metricCost h δ η e.1 .root =
          metricPotential h δ η e.1 + metricPotential h δ η (MetricCity.root : MetricCity k) := by
        simpa [hr2] using htight e he
      exact metricPotential_tight_root_left hη hηδ hne1 ht1
  have hS_root_card : (S.filter (fun e => e.2 = .root)).card = 1 := by
    rw [hS_root, card_arcs_filter_snd ht (fun v => v = MetricCity.root),
      Finset.filter_eq' _ MetricCity.root]
    simp
  have hS_rest : S.filter (fun e => ¬ e.2 = .root) = entries metricCut r l := by
    ext e
    simp only [S, Finset.mem_filter, List.mem_toFinset, mem_entries]
    constructor
    · rintro ⟨⟨he, hout1⟩, hne2⟩
      refine ⟨he, ?_, ?_⟩
      · cases h1 : e.1 <;> simp [h1, isOuter] at hout1 ⊢
        rfl
      · cases h1 : e.1 with
        | root => simp [h1, isOuter] at hout1
        | inn _ _ => simp [h1, isOuter] at hout1
        | out i =>
          cases h2 : e.2 with
          | root => exact absurd h2 hne2
          | inn _ _ => rfl
          | out j =>
            have hij : i ≠ j := by
              intro h
              apply hne_arc e he
              rw [h1, h2, h]
            have hlt := metricPotential_outer_outer_strict (k := k) (h := h) (δ := δ) hη hij
            have ht1 := htight e he
            rw [h1, h2] at ht1
            linarith only [hlt, ht1]
    · rintro ⟨he, hcut1, hcut2⟩
      have hne2 : e.2 ≠ .root := by
        intro h2
        rw [h2] at hcut2
        simp [metricCut] at hcut2
      refine ⟨⟨he, ?_⟩, hne2⟩
      cases h1 : e.1 with
      | out _ => rfl
      | inn _ _ =>
        rw [h1] at hcut1
        simp [metricCut] at hcut1
      | root =>
        have ht1 : metricCost h δ η .root e.2 =
            metricPotential h δ η (MetricCity.root : MetricCity k) + metricPotential h δ η e.2 := by
          simpa [h1] using htight e he
        have hout2 := metricPotential_tight_root_right hη hηδ hne2 ht1
        cases h2 : e.2 <;> simp [h2, isOuter, metricCut] at hout2 hcut2
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun e => e.2 = .root)
  rw [hS_card, hS_root_card, hS_rest] at hpart
  rw [SelectedCutTours.closed_crossing, ← SelectedCutTours.card_entries metricCut ht]
  omega

/-- Complete `(3 * k + 2)`-city metric witness at local gauge gap `3 * δ - η`. -/
theorem metric_family_sharp (k : ℕ) (hk : 1 ≤ k) {h δ η : ℝ}
    (hh : 0 < h) (hη : 0 ≤ η) (hηδ : η ≤ δ) (hδh : δ + η ≤ h) :
    let H := h + (3 * δ - η)
    Fintype.card (MetricCity k) = 3 * k + 2 ∧
    (∃ v : MetricCity k, metricCut v = false) ∧
    (∃ v : MetricCity k, metricCut v = true) ∧
    (∀ u : MetricCity k, metricCost h δ η u u = 0) ∧
    (∀ u v : MetricCity k, u ≠ v → 0 < metricCost h δ η u v) ∧
    (∀ u v : MetricCity k, metricCost h δ η u v = metricCost h δ η v u) ∧
    (∀ x y z : MetricCity k, metricCost h δ η x z ≤ metricCost h δ η x y + metricCost h δ η y z) ∧
    (∀ a b c w : MetricCity k, metricCost h δ η a c + metricCost h δ η b w ≤
      max (metricCost h δ η a b + metricCost h δ η c w)
        (metricCost h δ η b c + metricCost h δ η a w) + 2 * δ) ∧
    (∀ u : MetricCity k, metricCost h δ η u .root ≤ metricRadius h δ) ∧
    (∀ v y : MetricCity k, metricCut v = true → metricCut y = true →
      HyperbolicGauge.gauge (metricCost h δ η) .root (metricRadius h δ) v y ≤ h) ∧
    (∀ u v : MetricCity k, metricCut u = false → metricCut v = true →
      H ≤ HyperbolicGauge.gauge (metricCost h δ η) .root (metricRadius h δ) u v) ∧
    H - h = 3 * δ - η ∧
    IsTour (MetricCity.root : MetricCity k) (metricTour k) ∧
    crossing metricCut (MetricCity.root : MetricCity k) (metricTour k) MetricCity.root = 2 * k ∧
    (∀ l : List (MetricCity k), IsTour MetricCity.root l →
      pathCost (metricCost h δ η) MetricCity.root (metricTour k) MetricCity.root ≤
        pathCost (metricCost h δ η) MetricCity.root l MetricCity.root) ∧
    (0 < η → ∀ r : MetricCity k, ∀ l : List (MetricCity k), IsTour r l →
      (∀ l' : List (MetricCity k), IsTour r l' →
        pathCost (metricCost h δ η) r l r ≤ pathCost (metricCost h δ η) r l' r) →
      crossing metricCut r l r = 2 * k) := by
  obtain ⟨ht, hcross, _, hopt⟩ := metricTour_optimal k (h := h) hη hηδ
  refine ⟨metricCity_card k,
    ⟨.root, rfl⟩,
    ⟨left ⟨0, by omega⟩, rfl⟩,
    metricCost_diag h δ η,
    fun u v huv => metricCost_pos hh hη hηδ huv,
    metricCost_symm h δ η,
    metricCost_triangle hη hηδ hδh,
    metricCost_four_point (le_of_lt hh) hη hηδ,
    metricCost_root_le (le_of_lt hh) (le_trans hη hηδ),
    fun v y hv hy => metricCost_gauge_inside (le_of_lt hh) hv hy,
    fun u v hu hv => metricCost_gauge_cross hη hηδ hu hv,
    by ring,
    ht, hcross, hopt,
    fun hηpos r l htr hor => metricCost_every_optimum_crossing k hηpos hηδ r l htr hor⟩

/-- At equality `h + 3 * δ = H` (`η = 0`), optimal crossings have no upper bound as `k` increases. -/
theorem metric_three_delta_unbounded_crossings (k : ℕ) (hk : 1 ≤ k) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hδh : δ ≤ h) :
    let H := h + 3 * δ
    Fintype.card (MetricCity k) = 3 * k + 2 ∧
    (∃ v : MetricCity k, metricCut v = false) ∧
    (∃ v : MetricCity k, metricCut v = true) ∧
    (∀ u : MetricCity k, metricCost h δ 0 u u = 0) ∧
    (∀ u v : MetricCity k, u ≠ v → 0 < metricCost h δ 0 u v) ∧
    (∀ u v : MetricCity k, metricCost h δ 0 u v = metricCost h δ 0 v u) ∧
    (∀ x y z : MetricCity k, metricCost h δ 0 x z ≤ metricCost h δ 0 x y + metricCost h δ 0 y z) ∧
    (∀ a b c w : MetricCity k, metricCost h δ 0 a c + metricCost h δ 0 b w ≤
      max (metricCost h δ 0 a b + metricCost h δ 0 c w)
        (metricCost h δ 0 b c + metricCost h δ 0 a w) + 2 * δ) ∧
    (∀ u : MetricCity k, metricCost h δ 0 u .root ≤ metricRadius h δ) ∧
    (∀ v y : MetricCity k, metricCut v = true → metricCut y = true →
      HyperbolicGauge.gauge (metricCost h δ 0) .root (metricRadius h δ) v y ≤ h) ∧
    (∀ u v : MetricCity k, metricCut u = false → metricCut v = true →
      H ≤ HyperbolicGauge.gauge (metricCost h δ 0) .root (metricRadius h δ) u v) ∧
    h + 3 * δ = H ∧
    IsTour (MetricCity.root : MetricCity k) (metricTour k) ∧
    crossing metricCut (MetricCity.root : MetricCity k) (metricTour k) MetricCity.root = 2 * k ∧
    ∀ l : List (MetricCity k), IsTour MetricCity.root l →
      pathCost (metricCost h δ 0) MetricCity.root (metricTour k) MetricCity.root ≤
        pathCost (metricCost h δ 0) MetricCity.root l MetricCity.root := by
  have hmain := metric_family_sharp k hk hh (le_refl 0) hδ (by linarith only [hδh])
  rcases hmain with ⟨hcard, hnf, hnt, hdiag, hpos, hsymm, htri, h4, hrad, hin, hcross_lo, _, ht, hcross, hopt, _⟩
  refine ⟨hcard, hnf, hnt, hdiag, hpos, hsymm, htri, h4, hrad, hin, ?_, rfl, ht, hcross, hopt⟩
  intro u v hu hv
  have := hcross_lo u v hu hv
  linarith only [this]

/-- Eight-city specialization (`k = 2`, `η = 0`) at equality `h + 3 * δ = H`. -/
theorem metric_three_delta_sharp {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (hδh : δ ≤ h) :
    let H := h + 3 * δ
    Fintype.card (MetricCity 2) = 8 ∧
    (∀ u : MetricCity 2, metricCost h δ 0 u u = 0) ∧
    (∀ u v : MetricCity 2, u ≠ v → 0 < metricCost h δ 0 u v) ∧
    (∀ u v : MetricCity 2, metricCost h δ 0 u v = metricCost h δ 0 v u) ∧
    (∀ x y z : MetricCity 2, metricCost h δ 0 x z ≤ metricCost h δ 0 x y + metricCost h δ 0 y z) ∧
    (∀ a b c w : MetricCity 2, metricCost h δ 0 a c + metricCost h δ 0 b w ≤
      max (metricCost h δ 0 a b + metricCost h δ 0 c w)
        (metricCost h δ 0 b c + metricCost h δ 0 a w) + 2 * δ) ∧
    (∀ u : MetricCity 2, metricCost h δ 0 u .root ≤ metricRadius h δ) ∧
    (∀ v y : MetricCity 2, metricCut v = true → metricCut y = true →
      HyperbolicGauge.gauge (metricCost h δ 0) .root (metricRadius h δ) v y ≤ h) ∧
    (∀ u v : MetricCity 2, metricCut u = false → metricCut v = true →
      H ≤ HyperbolicGauge.gauge (metricCost h δ 0) .root (metricRadius h δ) u v) ∧
    h + 3 * δ = H ∧
    IsTour (MetricCity.root : MetricCity 2) (metricTour 2) ∧
    crossing metricCut (MetricCity.root : MetricCity 2) (metricTour 2) MetricCity.root = 4 ∧
    ∀ l : List (MetricCity 2), IsTour MetricCity.root l →
      pathCost (metricCost h δ 0) MetricCity.root (metricTour 2) MetricCity.root ≤
        pathCost (metricCost h δ 0) MetricCity.root l MetricCity.root := by
  obtain ⟨hcard, _, _, hdiag, hpos, hsymm, htri, h4, hrad, hin, hcross_lo, heq, ht, hcross, hopt⟩ :=
    metric_three_delta_unbounded_crossings 2 (by omega) hh hδ hδh
  exact ⟨hcard, hdiag, hpos, hsymm, htri, h4, hrad, hin, hcross_lo, heq, ht, hcross, hopt⟩

end SharpMetric

#print axioms four_point_local_exchange
#print axioms four_point_clean_crossings_le_two
#print axioms four_point_crossing_bound
#print axioms four_point_exactly_two
#print axioms four_point_no_four_crossings_at_four_delta
#print axioms tight_arcs_of_tour_potential_eq
#print axioms metricCost_triangle
#print axioms metricCost_four_point
#print axioms metricTour_optimal
#print axioms metricCost_every_optimum_crossing
#print axioms metric_family_sharp
#print axioms metric_three_delta_unbounded_crossings
#print axioms metric_three_delta_sharp

end HyperbolicMetricSharp
