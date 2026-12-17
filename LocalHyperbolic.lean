import HyperbolicGauge

/-!
Local exchange principle for approximate ultrametrics and hyperbolic gauges.

Let `h` bound clean internal costs from above and `H` bound clean cross costs from below.
The local margin `h + 2 * e < H` gives a strict clean exchange.
The same exchange holds for a cost `q` that differs from `c` by a vertex potential on clean pairs.
For `HyperbolicGauge.gauge` with `e = 2 * δ`, the margin is `4 * δ`.
This margin is independent of the city count `n`.
Explicit four-city and rooted five-city examples test sharpness at equality.
-/

namespace LocalHyperbolic
open TSPRealTours SelectedCutTours GaugeUltrametricCut HyperbolicGauge

variable {V : Type*}

/-- The outer pair cost is at most the larger cross cost plus `2 * e`. -/
theorem outer_approx_ultrametric_bound (c : V → V → ℝ) (e : ℝ) (he : 0 ≤ e)
    {u v x y : V}
    (huvx : c u x ≤ max (c u v) (c v x) + e)
    (hvyx : c v x ≤ max (c v y) (c y x) + e)
    (hyx : c y x = c x y)
    (hvy : c v y ≤ c x y) :
    c u x ≤ max (c u v) (c x y) + 2 * e := by
  have hvx : c v x ≤ c x y + e := by
    rw [hyx, max_eq_right hvy] at hvyx
    exact hvyx
  have hmax : max (c u v) (c v x) ≤ max (c u v) (c x y) + e := by
    refine max_le ?_ ?_
    · exact le_trans (le_max_left _ _) (by linarith only [he])
    · exact le_trans hvx (add_le_add_right (le_max_right _ _) e)
  linarith only [huvx, hmax]

/-- A margin `h + 2 * e < H` gives the strict clean exchange for a potential-shifted cost `q`. -/
theorem local_exchange_of_reweight (c q : V → V → ℝ) (p : V → ℝ)
    (D : Finset V) (s : V → Bool) (h H e : ℝ)
    (he : 0 ≤ e) (hgap : h + 2 * e < H)
    (hc_symm : ∀ i j, i ∉ D → j ∉ D → c i j = c j i)
    (hultra : ∀ i j k, i ∉ D → j ∉ D → k ∉ D → c i k ≤ max (c i j) (c j k) + e)
    (hgauge : ∀ i j, i ∉ D → j ∉ D → i ≠ j → c i j = q i j + p i + p j)
    (hin : ∀ v y, s v = true → s y = true → v ∉ D → y ∉ D → v ≠ y → c v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → u ∉ D → v ∉ D → H ≤ c u v)
    {u v x y : V}
    (hu : s u = false) (hx : s x = false) (hv : s v = true) (hy : s y = true)
    (du : u ∉ D) (dv : v ∉ D) (dx : x ∉ D) (dy : y ∉ D)
    (hux : u ≠ x) (hvy : v ≠ y) :
    q u x + q v y < q u v + q x y := by
  have huv_ne : u ≠ v := fun heq => by rw [heq, hv] at hu; simp at hu
  have hxy_ne : x ≠ y := fun heq => by rw [heq, hy] at hx; simp at hx
  have hc_vy : c v y ≤ h := hin v y hv hy dv dy hvy
  have hc_uv : H ≤ c u v := hcross u v hu hv du dv
  have hc_xy : H ≤ c x y := hcross x y hx hy dx dy
  have hc_ux : c u x ≤ max (c u v) (c x y) + 2 * e :=
    outer_approx_ultrametric_bound c e he
      (hultra u v x du dv dx)
      (hultra v y x dv dy dx)
      (hc_symm y x dy dx)
      (by linarith only [hc_vy, hc_xy, hgap, he])
  have hmin : H ≤ min (c u v) (c x y) := le_min hc_uv hc_xy
  have hsum : min (c u v) (c x y) + max (c u v) (c x y) = c u v + c x y := min_add_max _ _
  have hc_lt : c u x + c v y < c u v + c x y := by
    linarith only [hc_ux, hc_vy, hgap, hmin, hsum]
  have h1 := hgauge u x du dx hux
  have h2 := hgauge v y dv dy hvy
  have h3 := hgauge u v du dv huv_ne
  have h4 := hgauge x y dx dy hxy_ne
  linarith only [hc_lt, h1, h2, h3, h4]

/-- A margin `h + 2 * e < H` gives the strict clean exchange directly for `c`. -/
theorem local_exchange (c : V → V → ℝ)
    (D : Finset V) (s : V → Bool) (h H e : ℝ)
    (he : 0 ≤ e) (hgap : h + 2 * e < H)
    (hc_symm : ∀ i j, i ∉ D → j ∉ D → c i j = c j i)
    (hultra : ∀ i j k, i ∉ D → j ∉ D → k ∉ D → c i k ≤ max (c i j) (c j k) + e)
    (hin : ∀ v y, s v = true → s y = true → v ∉ D → y ∉ D → v ≠ y → c v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → u ∉ D → v ∉ D → H ≤ c u v)
    {u v x y : V}
    (hu : s u = false) (hx : s x = false) (hv : s v = true) (hy : s y = true)
    (du : u ∉ D) (dv : v ∉ D) (dx : x ∉ D) (dy : y ∉ D)
    (hux : u ≠ x) (hvy : v ≠ y) :
    c u x + c v y < c u v + c x y :=
  local_exchange_of_reweight c c (fun _ => 0) D s h H e he hgap hc_symm hultra
    (fun _ _ _ _ _ => by ring) hin hcross hu hx hv hy du dv dx dy hux hvy

private theorem clean_symm_of_reweight (c q : V → V → ℝ) (p : V → ℝ) (D : Finset V)
    (hq_symm : ∀ i j, q i j = q j i)
    (hgauge : ∀ i j, i ∉ D → j ∉ D → i ≠ j → c i j = q i j + p i + p j) :
    ∀ i j, i ∉ D → j ∉ D → c i j = c j i := by
  intro i j hi hj
  by_cases hij : i = j
  · subst j
    rfl
  · rw [hgauge i j hi hj hij, hgauge j i hj hi (Ne.symm hij), hq_symm i j]
    ring

/-- An optimal tour has a maximum of two clean crossings. -/
theorem clean_crossings_le_two_of_reweight [DecidableEq V]
    (c q : V → V → ℝ) (p : V → ℝ)
    (hq_symm : ∀ i j, q i j = q j i)
    (D : Finset V) (s : V → Bool) (h H e : ℝ)
    (he : 0 ≤ e) (hgap : h + 2 * e < H)
    (hultra : ∀ i j k, i ∉ D → j ∉ D → k ∉ D → c i k ≤ max (c i j) (c j k) + e)
    (hgauge : ∀ i j, i ∉ D → j ∉ D → i ≠ j → c i j = q i j + p i + p j)
    (hin : ∀ v y, s v = true → s y = true → v ∉ D → y ∉ D → v ≠ y → c v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → u ∉ D → v ∉ D → H ≤ c u v)
    (r : V) (l : List V) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost q r l r ≤ pathCost q r l' r) :
    ((arcs r l r).toFinset.filter
      (fun edge => s edge.1 ≠ s edge.2 ∧ edge.1 ∉ D ∧ edge.2 ∉ D)).card ≤ 2 := by
  have hc_symm := clean_symm_of_reweight c q p D hq_symm hgauge
  refine SelectedCutTours.clean_crossings_le_two q hq_symm s r l ht D ?_ ho
  intro u v x y hu hx hv hy du dv dx dy hux hvy
  exact local_exchange_of_reweight c q p D s h H e he hgap hc_symm hultra hgauge
    hin hcross hu hx hv hy du dv dx dy hux hvy

/-- An optimal tour has a maximum of `2 * D.card + 2` crossings. -/
theorem crossing_bound_of_reweight
    (c q : V → V → ℝ) (p : V → ℝ)
    (hq_symm : ∀ i j, q i j = q j i)
    (D : Finset V) (s : V → Bool) (h H e : ℝ)
    (he : 0 ≤ e) (hgap : h + 2 * e < H)
    (hultra : ∀ i j k, i ∉ D → j ∉ D → k ∉ D → c i k ≤ max (c i j) (c j k) + e)
    (hgauge : ∀ i j, i ∉ D → j ∉ D → i ≠ j → c i j = q i j + p i + p j)
    (hin : ∀ v y, s v = true → s y = true → v ∉ D → y ∉ D → v ≠ y → c v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → u ∉ D → v ∉ D → H ≤ c u v)
    (r : V) (l : List V) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost q r l r ≤ pathCost q r l' r) :
    crossing s r l r ≤ 2 * D.card + 2 := by
  have hc_symm := clean_symm_of_reweight c q p D hq_symm hgauge
  refine SelectedCutTours.crossing_bound q hq_symm s r l ht D ?_ ho
  intro u v x y hu hx hv hy du dv dx dy hux hvy
  exact local_exchange_of_reweight c q p D s h H e he hgap hc_symm hultra hgauge
    hin hcross hu hx hv hy du dv dx dy hux hvy

/-- An optimal tour crosses a proper cut two times when no city is dirty. -/
theorem exactly_two_of_reweight
    (c q : V → V → ℝ) (p : V → ℝ)
    (hq_symm : ∀ i j, q i j = q j i)
    (s : V → Bool) (h H e : ℝ)
    (he : 0 ≤ e) (hgap : h + 2 * e < H)
    (hultra : ∀ i j k, c i k ≤ max (c i j) (c j k) + e)
    (hgauge : ∀ i j, i ≠ j → c i j = q i j + p i + p j)
    (hin : ∀ v y, s v = true → s y = true → v ≠ y → c v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → H ≤ c u v)
    (hnf : ∃ v, s v = false) (hnt : ∃ v, s v = true)
    (r : V) (l : List V) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost q r l r ≤ pathCost q r l' r) :
    crossing s r l r = 2 := by
  have hex : ∀ u v x y, s u = false → s x = false → s v = true → s y = true →
      u ≠ x → v ≠ y → q u x + q v y < q u v + q x y := by
    intro u v x y hu hx hv hy hux hvy
    have hc_symm := clean_symm_of_reweight c q p ∅ hq_symm (fun i j _ _ hij => hgauge i j hij)
    exact local_exchange_of_reweight c q p ∅ s h H e he hgap hc_symm
      (fun i j k _ _ _ => hultra i j k)
      (fun i j _ _ hij => hgauge i j hij)
      (fun v y hv hy _ _ hne => hin v y hv hy hne)
      (fun u v hu hv _ _ => hcross u v hu hv)
      hu hx hv hy (Finset.not_mem_empty u) (Finset.not_mem_empty v)
      (Finset.not_mem_empty x) (Finset.not_mem_empty y) hux hvy
  cases hr : s r
  · exact SelectedCutTours.exactly_two q hq_symm s r l ht hr hnt hex ho
  · rw [← crossing_compl]
    have hr' : sᶜ r = false := by simp [Bool.compl_eq_bnot, hr]
    obtain ⟨v₀, hv₀⟩ := hnf
    refine SelectedCutTours.exactly_two q hq_symm sᶜ r l ht hr'
      ⟨v₀, by simp [Bool.compl_eq_bnot, hv₀]⟩ ?_ ho
    intro a b x y ha hx hb hy hax hby
    simp only [Pi.compl_apply, Bool.compl_eq_bnot, Bool.not_eq_false', Bool.not_eq_true']
      at ha hx hb hy
    rw [add_comm (q a x), hq_symm a b, hq_symm x y]
    exact hex b a y x hb hy ha hx hby hax

private theorem reweight_potential_approx_ultrametric
    (d : V → V → ℝ) (r₀ : V) (M δ : ℝ) (D : Finset V)
    (hhyp : ∀ i j k, i ∉ D → j ∉ D → k ∉ D →
      d i k + d j r₀ ≤ max (d i j + d k r₀) (d j k + d i r₀) + 2 * δ) :
    ∀ i j k, i ∉ D → j ∉ D → k ∉ D →
      reweight d (HyperbolicGauge.potential d r₀ M) i k ≤
        max (reweight d (HyperbolicGauge.potential d r₀ M) i j)
          (reweight d (HyperbolicGauge.potential d r₀ M) j k) + 2 * δ := by
  intro i j k hi hj hk
  have h := hhyp i j k hi hj hk
  simp only [reweight, HyperbolicGauge.potential]
  rcases le_total (d i j + d k r₀) (d j k + d i r₀) with hle | hle
  · rw [max_eq_right hle] at h
    exact le_trans (by linarith only [h]) (add_le_add_right (le_max_right _ _) (2 * δ))
  · rw [max_eq_left hle] at h
    exact le_trans (by linarith only [h]) (add_le_add_right (le_max_left _ _) (2 * δ))

private theorem gauge_eq_reweight_of_ne [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M : ℝ) {i j : V} (hij : i ≠ j) :
    HyperbolicGauge.gauge d r₀ M i j = reweight d (HyperbolicGauge.potential d r₀ M) i j := by
  rw [HyperbolicGauge.gauge_eq_reweightOffDiag]
  simp [reweightOffDiag, hij]

/-- A margin `h + 4 * δ < H` on `HyperbolicGauge.gauge` gives the strict clean exchange for `d`. -/
theorem hyperbolic_local_exchange [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (D : Finset V) (s : V → Bool)
    (hδ : 0 ≤ δ) (hgap : h + 4 * δ < H)
    (hd_symm : ∀ i j, i ∉ D → j ∉ D → d i j = d j i)
    (hhyp : ∀ i j k, i ∉ D → j ∉ D → k ∉ D →
      d i k + d j r₀ ≤ max (d i j + d k r₀) (d j k + d i r₀) + 2 * δ)
    (hin : ∀ v y, s v = true → s y = true → v ∉ D → y ∉ D → v ≠ y →
      HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → u ∉ D → v ∉ D →
      H ≤ HyperbolicGauge.gauge d r₀ M u v)
    {u v x y : V}
    (hu : s u = false) (hx : s x = false) (hv : s v = true) (hy : s y = true)
    (du : u ∉ D) (dv : v ∉ D) (dx : x ∉ D) (dy : y ∉ D)
    (hux : u ≠ x) (hvy : v ≠ y) :
    d u x + d v y < d u v + d x y := by
  refine local_exchange_of_reweight
    (reweight d (HyperbolicGauge.potential d r₀ M)) d (HyperbolicGauge.potential d r₀ M)
    D s h H (2 * δ) (by linarith only [hδ]) (by linarith only [hgap])
    ?_ (reweight_potential_approx_ultrametric d r₀ M δ D hhyp)
    (fun _ _ _ _ _ => rfl) ?_ ?_ hu hx hv hy du dv dx dy hux hvy
  · intro i j hi hj
    simp only [reweight]
    rw [hd_symm i j hi hj]
    ring
  · intro v y hv hy dv dy hne
    rw [← gauge_eq_reweight_of_ne d r₀ M hne]
    exact hin v y hv hy dv dy hne
  · intro u v hu hv du dv
    have huv : u ≠ v := fun heq => by rw [heq, hv] at hu; simp at hu
    rw [← gauge_eq_reweight_of_ne d r₀ M huv]
    exact hcross u v hu hv du dv

/-- A `4 * δ` margin on `HyperbolicGauge.gauge` limits clean crossings of a `d`-optimal tour to two. -/
theorem hyperbolic_clean_crossings_le_two [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (D : Finset V) (s : V → Bool)
    (hδ : 0 ≤ δ) (hgap : h + 4 * δ < H)
    (hd_symm : ∀ i j, d i j = d j i)
    (hhyp : ∀ i j k, i ∉ D → j ∉ D → k ∉ D →
      d i k + d j r₀ ≤ max (d i j + d k r₀) (d j k + d i r₀) + 2 * δ)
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
  exact hyperbolic_local_exchange d r₀ M δ h H D s hδ hgap
    (fun i j _ _ => hd_symm i j) hhyp hin hcross hu hx hv hy du dv dx dy hux hvy

/-- A `4 * δ` margin on `HyperbolicGauge.gauge` gives the `2 * D.card + 2` crossing bound for `d`. -/
theorem hyperbolic_crossing_bound [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (D : Finset V) (s : V → Bool)
    (hδ : 0 ≤ δ) (hgap : h + 4 * δ < H)
    (hd_symm : ∀ i j, d i j = d j i)
    (hhyp : ∀ i j k, i ∉ D → j ∉ D → k ∉ D →
      d i k + d j r₀ ≤ max (d i j + d k r₀) (d j k + d i r₀) + 2 * δ)
    (hin : ∀ v y, s v = true → s y = true → v ∉ D → y ∉ D → v ≠ y →
      HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → u ∉ D → v ∉ D →
      H ≤ HyperbolicGauge.gauge d r₀ M u v)
    (r : V) (l : List V) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost d r l r ≤ pathCost d r l' r) :
    crossing s r l r ≤ 2 * D.card + 2 := by
  refine SelectedCutTours.crossing_bound d hd_symm s r l ht D ?_ ho
  intro u v x y hu hx hv hy du dv dx dy hux hvy
  exact hyperbolic_local_exchange d r₀ M δ h H D s hδ hgap
    (fun i j _ _ => hd_symm i j) hhyp hin hcross hu hx hv hy du dv dx dy hux hvy

/-- A `4 * δ` margin on `HyperbolicGauge.gauge` forces two crossings when no city is dirty. -/
theorem hyperbolic_exactly_two [DecidableEq V]
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (s : V → Bool)
    (hδ : 0 ≤ δ) (hgap : h + 4 * δ < H)
    (hd_symm : ∀ i j, d i j = d j i)
    (hhyp : ∀ i j k, d i k + d j r₀ ≤ max (d i j + d k r₀) (d j k + d i r₀) + 2 * δ)
    (hin : ∀ v y, s v = true → s y = true → v ≠ y → HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u v, s u = false → s v = true → H ≤ HyperbolicGauge.gauge d r₀ M u v)
    (hnf : ∃ v, s v = false) (hnt : ∃ v, s v = true)
    (r : V) (l : List V) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost d r l r ≤ pathCost d r l' r) :
    crossing s r l r = 2 := by
  refine exactly_two_of_reweight
    (reweight d (HyperbolicGauge.potential d r₀ M)) d (HyperbolicGauge.potential d r₀ M)
    hd_symm s h H (2 * δ) (by linarith only [hδ]) (by linarith only [hgap])
    (fun i j k => reweight_potential_approx_ultrametric d r₀ M δ ∅
      (fun a b c _ _ _ => hhyp a b c) i j k
      (Finset.not_mem_empty i) (Finset.not_mem_empty j) (Finset.not_mem_empty k))
    (fun _ _ _ => rfl) ?_ ?_ hnf hnt r l ht ho
  · intro v y hv hy hne
    rw [← gauge_eq_reweight_of_ne d r₀ M hne]
    exact hin v y hv hy hne
  · intro u v hu hv
    have huv : u ≠ v := fun heq => by rw [heq, hv] at hu; simp at hu
    rw [← gauge_eq_reweight_of_ne d r₀ M huv]
    exact hcross u v hu hv

/-!
Sharpness examples at equality.

On four cities with `H = h + 2 * e`, `sharpCost` obeys all hypotheses.
This table gives equality in the pairwise exchange `c 0 1 + c 2 3 = c 0 2 + c 1 3`.
On four cities, a four-crossing tour uses the two opposite cross matchings.
Thus the tour-level threshold on four cities is `h + e < H`, and `tourSharpCost` reaches equality.
With a fifth root city, `hyperbolicSharpCost` reaches equality for `HyperbolicGauge.gauge`
at `H = h + 4 * δ`.
-/

/-- Cut with parts `{0, 1}` and `{2, 3}` on `Fin 4`. -/
def sharpCut : Fin 4 → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true

/-- Symmetric four-city cost table at equality `H = h + 2 * e`. -/
def sharpCost (h e : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 0
  | 0, 1 => h + 4 * e
  | 0, 2 => h + 2 * e
  | 0, 3 => h + 3 * e
  | 1, 0 => h + 4 * e
  | 1, 1 => 0
  | 1, 2 => h + 3 * e
  | 1, 3 => h + 2 * e
  | 2, 0 => h + 2 * e
  | 2, 1 => h + 3 * e
  | 2, 2 => 0
  | 2, 3 => h
  | 3, 0 => h + 3 * e
  | 3, 1 => h + 2 * e
  | 3, 2 => h
  | 3, 3 => 0

theorem sharpCost_symm (h e : ℝ) (i j : Fin 4) :
    sharpCost h e i j = sharpCost h e j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem sharpCost_diag (h e : ℝ) (i : Fin 4) :
    sharpCost h e i i = 0 := by
  fin_cases i <;> rfl

theorem sharpCost_nonneg {h e : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e) (i j : Fin 4) :
    0 ≤ sharpCost h e i j := by
  fin_cases i <;> fin_cases j <;> simp only [sharpCost] <;> linarith

theorem sharpCost_approx_ultrametric {h e : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e) (i j k : Fin 4) :
    sharpCost h e i k ≤ max (sharpCost h e i j) (sharpCost h e j k) + e := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [sharpCost]
  all_goals
    first
    | exact le_trans (by linarith) (add_le_add_right (le_max_left _ _) e)
    | exact le_trans (by linarith) (add_le_add_right (le_max_right _ _) e)

theorem sharpCost_triangle {h e : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e) (heh : e ≤ h) (i j k : Fin 4) :
    sharpCost h e i k ≤ sharpCost h e i j + sharpCost h e j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [sharpCost] <;> linarith

theorem sharpCost_inside {h e : ℝ} (hh : 0 ≤ h) {v y : Fin 4}
    (hv : sharpCut v = true) (hy : sharpCut y = true) :
    sharpCost h e v y ≤ h := by
  fin_cases v <;> fin_cases y <;> simp [sharpCut, sharpCost] at hv hy ⊢ <;> linarith

theorem sharpCost_cross {h e : ℝ} (he : 0 ≤ e) {u v : Fin 4}
    (hu : sharpCut u = false) (hv : sharpCut v = true) :
    h + 2 * e ≤ sharpCost h e u v := by
  fin_cases u <;> fin_cases v <;> simp [sharpCut, sharpCost] at hu hv ⊢ <;> linarith

/-- `sharpCost` gives equality in the exchange at `H = h + 2 * e`. -/
theorem sharpCost_exchange_eq (h e : ℝ) :
    sharpCost h e 0 1 + sharpCost h e 2 3 = sharpCost h e 0 2 + sharpCost h e 1 3 := by
  simp only [sharpCost]
  ring

/-- On `sharpCost`, the four-crossing tour costs `2 * e` more than a two-crossing tour. -/
theorem sharpCost_four_crossing_gap (h e : ℝ) :
    pathCost (sharpCost h e) 0 [1, 3, 2] 0 + 2 * e =
      pathCost (sharpCost h e) 0 [2, 1, 3] 0 := by
  simp only [pathCost, sharpCost]
  ring

/-- On four cities, `h + e < H` gives a strict gain on one of the two cross-pair exchanges. -/
theorem four_city_disjunctive_exchange (c : V → V → ℝ) (h H e : ℝ)
    (hgap : h + e < H)
    {u v x y : V}
    (huvx : c u x ≤ max (c u v) (c v x) + e)
    (huyx : c u x ≤ max (c u y) (c y x) + e)
    (hvx_symm : c v x = c x v) (hyx_symm : c y x = c x y)
    (hvy : c v y ≤ h)
    (huv : H ≤ c u v) (hxy : H ≤ c x y) (huy : H ≤ c u y) (hxv : H ≤ c x v) :
    c u x + c v y < c u v + c x y ∨ c u x + c v y < c u y + c x v := by
  by_contra hnot
  push_neg at hnot
  obtain ⟨h1, h2⟩ := hnot
  rw [hvx_symm] at huvx
  rw [hyx_symm] at huyx
  have ha : c u v + c x y ≤ c x v + h + e := by
    rcases le_total (c u v) (c x v) with hle | hle
    · rw [max_eq_right hle] at huvx
      linarith only [h1, huvx, hvy]
    · rw [max_eq_left hle] at huvx
      linarith only [h1, huvx, hvy, hxy, hgap]
  have hb : c u y + c x v ≤ c x y + h + e := by
    rcases le_total (c u y) (c x y) with hle | hle
    · rw [max_eq_right hle] at huyx
      linarith only [h2, huyx, hvy]
    · rw [max_eq_left hle] at huyx
      linarith only [h2, huyx, hvy, hxv, hgap]
  linarith only [ha, hb, huv, huy, hgap]

/-- Symmetric four-city cost table at `H = h + e` with an optimal four-crossing tour. -/
def tourSharpCost (h e : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 0
  | 0, 1 => h + 2 * e
  | 0, 2 => h + e
  | 0, 3 => h + e
  | 1, 0 => h + 2 * e
  | 1, 1 => 0
  | 1, 2 => h + e
  | 1, 3 => h + e
  | 2, 0 => h + e
  | 2, 1 => h + e
  | 2, 2 => 0
  | 2, 3 => h
  | 3, 0 => h + e
  | 3, 1 => h + e
  | 3, 2 => h
  | 3, 3 => 0

theorem tourSharpCost_symm (h e : ℝ) (i j : Fin 4) :
    tourSharpCost h e i j = tourSharpCost h e j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem tourSharpCost_approx_ultrametric {h e : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e) (i j k : Fin 4) :
    tourSharpCost h e i k ≤ max (tourSharpCost h e i j) (tourSharpCost h e j k) + e := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [tourSharpCost]
  all_goals
    first
    | exact le_trans (by linarith) (add_le_add_right (le_max_left _ _) e)
    | exact le_trans (by linarith) (add_le_add_right (le_max_right _ _) e)

theorem tourSharpCost_inside {h e : ℝ} (hh : 0 ≤ h) {v y : Fin 4}
    (hv : sharpCut v = true) (hy : sharpCut y = true) :
    tourSharpCost h e v y ≤ h := by
  fin_cases v <;> fin_cases y <;> simp [sharpCut, tourSharpCost] at hv hy ⊢ <;> linarith

theorem tourSharpCost_cross {h e : ℝ} {u v : Fin 4}
    (hu : sharpCut u = false) (hv : sharpCut v = true) :
    h + e ≤ tourSharpCost h e u v := by
  fin_cases u <;> fin_cases v <;> simp [sharpCut, tourSharpCost] at hu hv ⊢

/-- The tour `[2, 1, 3]` is optimal on `tourSharpCost` and has four crossings. -/
theorem tourSharpCost_four_crossing_opt (h e : ℝ) :
    IsTour (0 : Fin 4) [2, 1, 3] ∧
    crossing sharpCut (0 : Fin 4) [2, 1, 3] 0 = 4 ∧
    ∀ l : List (Fin 4), IsTour 0 l →
      pathCost (tourSharpCost h e) 0 [2, 1, 3] 0 ≤ pathCost (tourSharpCost h e) 0 l 0 := by
  have ht213 : IsTour (0 : Fin 4) [2, 1, 3] := by
    refine ⟨by decide, by decide, fun v => ?_⟩
    fin_cases v <;> decide
  refine ⟨ht213, by decide, fun l hl => ?_⟩
  have hperm : l.Perm [2, 1, 3] := GaugeUltrametricCut.tour_perm hl ht213
  have hlen : l.length = 3 := hperm.length_eq
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hnd : [a, b, c].Nodup := hl.1
    have h0 : (0 : Fin 4) ∉ [a, b, c] := hl.2.1
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals
      try simp at hnd h0
      try (simp only [pathCost, tourSharpCost]; linarith)
  · simp at hlen

/-- Cut with parts `{0, 1, 4}` and `{2, 3}` on `Fin 5`. -/
def hyperbolicSharpCut : Fin 5 → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true
  | 4 => false

/-- Rooted five-city symmetric distance table at equality `H = h + 4 * δ` for `HyperbolicGauge.gauge`. -/
def hyperbolicSharpCost (h δ : ℝ) : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 0
  | 0, 1 => h + 8 * δ
  | 0, 2 => h + 4 * δ
  | 0, 3 => h + 6 * δ
  | 0, 4 => h + 4 * δ
  | 1, 0 => h + 8 * δ
  | 1, 1 => 0
  | 1, 2 => h + 6 * δ
  | 1, 3 => h + 4 * δ
  | 1, 4 => h + 4 * δ
  | 2, 0 => h + 4 * δ
  | 2, 1 => h + 6 * δ
  | 2, 2 => 0
  | 2, 3 => h
  | 2, 4 => h + 4 * δ
  | 3, 0 => h + 6 * δ
  | 3, 1 => h + 4 * δ
  | 3, 2 => h
  | 3, 3 => 0
  | 3, 4 => h + 4 * δ
  | 4, 0 => h + 4 * δ
  | 4, 1 => h + 4 * δ
  | 4, 2 => h + 4 * δ
  | 4, 3 => h + 4 * δ
  | 4, 4 => 0

theorem hyperbolicSharpCost_symm (h δ : ℝ) (i j : Fin 5) :
    hyperbolicSharpCost h δ i j = hyperbolicSharpCost h δ j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem hyperbolicSharpCost_nonneg {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (i j : Fin 5) :
    0 ≤ hyperbolicSharpCost h δ i j := by
  fin_cases i <;> fin_cases j <;> simp only [hyperbolicSharpCost] <;> linarith

theorem hyperbolicSharpCost_root_le {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (i : Fin 5) :
    hyperbolicSharpCost h δ i 4 ≤ h + 4 * δ := by
  fin_cases i <;> simp only [hyperbolicSharpCost] <;> linarith

private theorem hyperbolicSharpCost_le_max {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (i j : Fin 5) :
    hyperbolicSharpCost h δ i j ≤ h + 8 * δ := by
  fin_cases i <;> fin_cases j <;> simp only [hyperbolicSharpCost] <;> linarith

private theorem hyperbolicSharpCost_castSucc (h δ : ℝ) (i j : Fin 4) :
    hyperbolicSharpCost h δ i.castSucc j.castSucc = sharpCost h (2 * δ) i j := by
  fin_cases i <;> fin_cases j <;> dsimp [hyperbolicSharpCost, sharpCost] <;> ring

private theorem hyperbolicSharpCost_castSucc_last (h δ : ℝ) (i : Fin 4) :
    hyperbolicSharpCost h δ i.castSucc 4 = h + 4 * δ := by
  fin_cases i <;> rfl

private theorem hyperbolicSharpCost_last_castSucc (h δ : ℝ) (i : Fin 4) :
    hyperbolicSharpCost h δ 4 i.castSucc = h + 4 * δ := by
  fin_cases i <;> rfl

/-- `hyperbolicSharpCost` obeys rooted `δ`-hyperbolicity at root `4`. -/
theorem hyperbolicSharpCost_four_point {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (i j k : Fin 5) :
    hyperbolicSharpCost h δ i k + hyperbolicSharpCost h δ j 4 ≤
      max (hyperbolicSharpCost h δ i j + hyperbolicSharpCost h δ k 4)
        (hyperbolicSharpCost h δ j k + hyperbolicSharpCost h δ i 4) + 2 * δ := by
  have hlast : (Fin.last 4 : Fin 5) = 4 := rfl
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [hlast, hyperbolicSharpCost, add_zero, max_self]; linarith
      · simp only [hlast, hyperbolicSharpCost_last_castSucc, hyperbolicSharpCost_castSucc_last]
        have h44 : hyperbolicSharpCost h δ 4 4 = 0 := rfl
        exact le_trans (by linarith) (add_le_add_right (le_max_left _ _) (2 * δ))
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [hlast, hyperbolicSharpCost_last_castSucc, hyperbolicSharpCost_castSucc_last]
        have h44 : hyperbolicSharpCost h δ 4 4 = 0 := rfl
        exact le_trans (by linarith) (add_le_add_right (le_max_left _ _) (2 * δ))
      · simp only [hlast, hyperbolicSharpCost_last_castSucc, hyperbolicSharpCost_castSucc_last]
        exact le_trans (by linarith) (add_le_add_right (le_max_left _ _) (2 * δ))
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [hlast, hyperbolicSharpCost_castSucc_last]
        have h44 : hyperbolicSharpCost h δ 4 4 = 0 := rfl
        exact le_trans (by linarith) (add_le_add_right (le_max_left _ _) (2 * δ))
      · simp only [hlast, hyperbolicSharpCost_castSucc_last]
        have hle := hyperbolicSharpCost_le_max hh hδ i.castSucc k.castSucc
        have h44 : hyperbolicSharpCost h δ 4 4 = 0 := rfl
        exact le_trans (by linarith) (add_le_add_right (le_max_left _ _) (2 * δ))
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [hlast, hyperbolicSharpCost_castSucc_last]
        exact le_trans (by linarith) (add_le_add_right (le_max_right _ _) (2 * δ))
      · rw [hyperbolicSharpCost_castSucc, hyperbolicSharpCost_castSucc,
          hyperbolicSharpCost_castSucc, hyperbolicSharpCost_castSucc_last,
          hyperbolicSharpCost_castSucc_last, hyperbolicSharpCost_castSucc_last]
        have htri := sharpCost_approx_ultrametric hh (by linarith only [hδ] : 0 ≤ 2 * δ) i j k
        rcases le_total (sharpCost h (2 * δ) i j) (sharpCost h (2 * δ) j k) with hle | hle
        · rw [max_eq_right hle] at htri
          exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_right _ _) (2 * δ))
        · rw [max_eq_left hle] at htri
          exact le_trans (by linarith only [htri]) (add_le_add_right (le_max_left _ _) (2 * δ))

theorem hyperbolicSharpCost_gauge_inside {h δ : ℝ} (hh : 0 ≤ h) {v y : Fin 5}
    (hv : hyperbolicSharpCut v = true) (hy : hyperbolicSharpCut y = true) :
    HyperbolicGauge.gauge (hyperbolicSharpCost h δ) 4 (h + 4 * δ) v y ≤ h := by
  fin_cases v <;> fin_cases y <;>
    simp [hyperbolicSharpCut, HyperbolicGauge.gauge, hyperbolicSharpCost] at hv hy ⊢ <;> linarith

theorem hyperbolicSharpCost_gauge_cross {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) {u v : Fin 5}
    (hu : hyperbolicSharpCut u = false) (hv : hyperbolicSharpCut v = true) :
    h + 4 * δ ≤ HyperbolicGauge.gauge (hyperbolicSharpCost h δ) 4 (h + 4 * δ) u v := by
  fin_cases u <;> fin_cases v <;>
    simp [hyperbolicSharpCut, HyperbolicGauge.gauge, hyperbolicSharpCost] at hu hv ⊢ <;> linarith

/-- `hyperbolicSharpCost` gives equality in the exchange at `H = h + 4 * δ`. -/
theorem hyperbolicSharpCost_exchange_eq (h δ : ℝ) :
    hyperbolicSharpCost h δ 0 1 + hyperbolicSharpCost h δ 2 3 =
      hyperbolicSharpCost h δ 0 2 + hyperbolicSharpCost h δ 1 3 := by
  simp only [hyperbolicSharpCost]
  ring

#print axioms outer_approx_ultrametric_bound
#print axioms local_exchange_of_reweight
#print axioms local_exchange
#print axioms clean_crossings_le_two_of_reweight
#print axioms crossing_bound_of_reweight
#print axioms exactly_two_of_reweight
#print axioms hyperbolic_local_exchange
#print axioms hyperbolic_clean_crossings_le_two
#print axioms hyperbolic_crossing_bound
#print axioms hyperbolic_exactly_two
#print axioms sharpCost_approx_ultrametric
#print axioms sharpCost_exchange_eq
#print axioms four_city_disjunctive_exchange
#print axioms tourSharpCost_four_crossing_opt
#print axioms hyperbolicSharpCost_four_point
#print axioms hyperbolicSharpCost_exchange_eq

end LocalHyperbolic
