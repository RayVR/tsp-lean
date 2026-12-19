import FourChains
import FourLegCuts
import RelabelPoint

/-!
# Four-thirds tour limit for four tight chains with a tight pair

A subtour point on `Σ i : Fin 4, W i` has tight suffix cuts on each arm `W i`.
One pair of different blocks `block i ∪ block j` also has cut weight `2`.
A permutation `p` of `Fin 4` sends `(0, 1)` to `(i, j)` and gives an equivalence with
`(W (p 0) ⊕ W (p 1)) ⊕ (W (p 2) ⊕ W (p 3))`.
`FourChains.four_chains_four_thirds` and `RelabelPoint` then give a metric tour at each root.
This bound subtracts `2 / 3 * m` for a distance lower bound `m` between different vertices.
It also gives a strict `4 / 3` limit for positive metrics.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

private lemma metric_nonneg {V : Type*} {c : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) (u v : V) :
    0 ≤ c u v := by
  have h := htri u v u
  rw [h0 u, hc v u] at h
  linarith

private lemma exists_perm_pair {i j : Fin 4} (hij : i ≠ j) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = i ∧ p 1 = j := by
  let p₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  let j' : Fin 4 := p₁.symm j
  have hj'0 : j' ≠ 0 := by
    intro h
    have hji : j = i := by
      have h1 : p₁ j' = p₁ 0 := congrArg p₁ h
      simpa [p₁, j'] using h1
    exact hij hji.symm
  let p₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 j'
  refine ⟨p₁ * p₂, ?_, ?_⟩
  · have h0 : p₂ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hj'0.symm
    simp [Equiv.Perm.mul_apply, h0, p₁]
  · have h1 : p₂ 1 = j' := Equiv.swap_apply_left 1 j'
    simp [Equiv.Perm.mul_apply, h1, j']

private def sigmaFin4Equiv (U : Fin 4 → Type) :
    ((U 0 ⊕ U 1) ⊕ (U 2 ⊕ U 3)) ≃ Σ k : Fin 4, U k where
  toFun
    | Sum.inl (Sum.inl a) => ⟨0, a⟩
    | Sum.inl (Sum.inr b) => ⟨1, b⟩
    | Sum.inr (Sum.inl c) => ⟨2, c⟩
    | Sum.inr (Sum.inr d) => ⟨3, d⟩
  invFun
    | ⟨⟨0, _⟩, a⟩ => Sum.inl (Sum.inl a)
    | ⟨⟨1, _⟩, b⟩ => Sum.inl (Sum.inr b)
    | ⟨⟨2, _⟩, c⟩ => Sum.inr (Sum.inl c)
    | ⟨⟨3, _⟩, d⟩ => Sum.inr (Sum.inr d)
  left_inv := by
    rintro ((a | b) | (c | d)) <;> rfl
  right_inv := by
    rintro ⟨k, u⟩
    fin_cases k <;> rfl

private def chainRelabelEquiv (W : Fin 4 → Type) (p : Equiv.Perm (Fin 4)) :
    ((W (p 0) ⊕ W (p 1)) ⊕ (W (p 2) ⊕ W (p 3))) ≃ Σ k : Fin 4, W k :=
  (sigmaFin4Equiv (fun k => W (p k))).trans (Equiv.sigmaCongrLeft p)

private lemma image_compl_equiv {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (e : V₁ ≃ V₂) (S : Finset V₁) :
    Sᶜ.image e = (S.image e)ᶜ := by
  ext v
  simp only [mem_image, mem_compl, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
    exact hu (e.injective h ▸ hu')
  · intro hv
    refine ⟨e.symm v, fun h => hv ⟨e.symm v, h, e.apply_symm_apply v⟩, e.apply_symm_apply v⟩

private lemma cutWeight_relabel_image {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (e : V₁ ≃ V₂) (x : V₂ → V₂ → ℝ) (S : Finset V₁) :
    FractionalCuts.cutWeight (fun u v => x (e u) (e v)) S =
      FractionalCuts.cutWeight x (S.image e) := by
  unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
  rw [← image_compl_equiv e S, Finset.sum_image (fun _ _ _ _ h => e.injective h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]

/-- Give a metric tour on four tight chains with a tight pair `block i ∪ block j`.
The tour cost is not more than `4 / 3` of the objective minus `1 / 3` of the cut cost across
`block i ∪ block j`. -/
theorem four_chains_pair_cut_bound {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {i j : Fin 4} (hij : i ≠ j)
    (htij : FractionalCuts.cutWeight x (block i ∪ block j) = 2)
    (r : Σ k, W k) {c : (Σ k, W k) → (Σ k, W k) → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x -
        (1 / 3 : ℝ) * ∑ u ∈ block i ∪ block j, ∑ v ∈ (block i ∪ block j)ᶜ, x u v * c u v := by
  obtain ⟨p, hp0, hp1⟩ := exists_perm_pair hij
  let V' := (W (p 0) ⊕ W (p 1)) ⊕ (W (p 2) ⊕ W (p 3))
  let e : V' ≃ Σ k : Fin 4, W k := chainRelabelEquiv W p
  let x' : V' → V' → ℝ := fun u v => x (e u) (e v)
  let c' : V' → V' → ℝ := fun u v => c (e u) (e v)
  have hx' : FractionalCuts.SubtourFeasible x' := HalfCuts.subtourFeasible_relabel e hx
  have htA : ∀ a : W (p 0), FractionalCuts.cutWeight x'
      ((Finset.univ.filter fun t : W (p 0) => a ≤ t).image
        (fun t => Sum.inl (Sum.inl t))) = 2 := by
    intro a
    rw [cutWeight_relabel_image e x, Finset.image_image]
    exact ht (p 0) a
  have htB : ∀ b : W (p 1), FractionalCuts.cutWeight x'
      ((Finset.univ.filter fun t : W (p 1) => b ≤ t).image
        (fun t => Sum.inl (Sum.inr t))) = 2 := by
    intro b
    rw [cutWeight_relabel_image e x, Finset.image_image]
    exact ht (p 1) b
  have htC : ∀ k : W (p 2), FractionalCuts.cutWeight x'
      ((Finset.univ.filter fun t : W (p 2) => k ≤ t).image
        (fun t => Sum.inr (Sum.inl t))) = 2 := by
    intro k
    rw [cutWeight_relabel_image e x, Finset.image_image]
    exact ht (p 2) k
  have htD : ∀ d : W (p 3), FractionalCuts.cutWeight x'
      ((Finset.univ.filter fun t : W (p 3) => d ≤ t).image
        (fun t => Sum.inr (Sum.inr t))) = 2 := by
    intro d
    rw [cutWeight_relabel_image e x, Finset.image_image]
    exact ht (p 3) d
  let SL : Finset V' := Finset.univ.image (Sum.inl : W (p 0) ⊕ W (p 1) → V')
  let SR : Finset V' := Finset.univ.image (Sum.inr : W (p 2) ⊕ W (p 3) → V')
  have hSL_img : SL.image e = block i ∪ block j := by
    ext z
    simp only [SL, block, mem_image, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨_, ⟨a | b, rfl⟩, rfl⟩
      · exact Or.inl ⟨hp0 ▸ a, by cases hp0; rfl⟩
      · exact Or.inr ⟨hp1 ▸ b, by cases hp1; rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · refine ⟨Sum.inl (Sum.inl (hp0.symm ▸ a)), ⟨Sum.inl (hp0.symm ▸ a), rfl⟩, ?_⟩
        cases hp0
        rfl
      · refine ⟨Sum.inl (Sum.inr (hp1.symm ▸ b)), ⟨Sum.inr (hp1.symm ▸ b), rfl⟩, ?_⟩
        cases hp1
        rfl
  have hSR_eq : SR = SLᶜ := by
    ext z
    cases z <;> simp [SL, SR]
  have hSR_img : SR.image e = (block i ∪ block j)ᶜ := by
    rw [hSR_eq, image_compl_equiv e SL, hSL_img]
  have htAB : FractionalCuts.cutWeight x' SL = 2 := by
    rw [cutWeight_relabel_image e x, hSL_img]
    exact htij
  obtain ⟨l', hl', hcost'⟩ :=
    four_chains_four_thirds (e.symm r) hx' htA htB htC htD htAB
      (fun u v => hc (e u) (e v)) (fun u => h0 (e u)) (fun u v w => htri (e u) (e v) (e w))
  obtain ⟨l, hl, hpath⟩ :=
    HalfCuts.tour_relabel e.symm c' (e.symm r) (TSPRealTours.pathCost c' (e.symm r) l' (e.symm r))
      ⟨l', hl', rfl⟩
  have hl_tour : TSPRealTours.IsTour r l := by
    simpa using hl
  have hpath_eq : TSPRealTours.pathCost c r l r =
      TSPRealTours.pathCost c' (e.symm r) l' (e.symm r) := by
    simpa [c'] using hpath
  have hobj : FractionalCuts.objective c' x' = FractionalCuts.objective c x :=
    HalfCuts.objective_relabel e c x
  have hcross :
      (∑ u : W (p 0) ⊕ W (p 1), ∑ v : W (p 2) ⊕ W (p 3),
        x' (Sum.inl u) (Sum.inr v) * c' (Sum.inl u) (Sum.inr v)) =
      ∑ u ∈ block i ∪ block j, ∑ v ∈ (block i ∪ block j)ᶜ, x u v * c u v := by
    rw [← hSR_img, ← hSL_img, Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    calc
      (∑ u : W (p 0) ⊕ W (p 1), ∑ v : W (p 2) ⊕ W (p 3),
          x' (Sum.inl u) (Sum.inr v) * c' (Sum.inl u) (Sum.inr v))
          = ∑ u ∈ SL, ∑ v ∈ SR, x' u v * c' u v := by
            rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      _ = ∑ u ∈ SL, ∑ v ∈ SR.image e, x (e u) v * c (e u) v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
  refine ⟨l, hl_tour, ?_⟩
  rw [hpath_eq, ← hobj, ← hcross]
  exact hcost'

/-- Give a metric tour on four tight chains with a tight pair of blocks.
If each distance between different vertices is not less than `m`, the cost is not more than
`4 / 3` of the objective minus `2 / 3 * m`. -/
theorem four_chains_tight_pair_lower {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hpair : ∃ i j : Fin 4, i ≠ j ∧ FractionalCuts.cutWeight x (block i ∪ block j) = 2)
    (r : Σ k, W k) {c : (Σ k, W k) → (Σ k, W k) → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    {m : ℝ} (hm : ∀ u v, u ≠ v → m ≤ c u v) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x - (2 / 3 : ℝ) * m := by
  obtain ⟨i, j, hij, htij⟩ := hpair
  obtain ⟨l, hl, hcost⟩ := four_chains_pair_cut_bound hx ht hij htij r hc h0 htri
  let S : Finset (Σ k, W k) := block i ∪ block j
  have hlb : (2 : ℝ) * m ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v * c u v := by
    calc
      (2 : ℝ) * m = FractionalCuts.cutWeight x S * m := by rw [htij]
      _ = (∑ u ∈ S, ∑ v ∈ Sᶜ, x u v) * m := rfl
      _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v * m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
      _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v * c u v := by
        refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
        have huv : u ≠ v := fun h => (Finset.mem_compl.mp hv) (h ▸ hu)
        exact mul_le_mul_of_nonneg_left (hm u v huv) (hx.nonneg u v)
  exact ⟨l, hl, by linarith⟩

/-- Give a metric tour on four tight chains with a tight pair of blocks.
The tour cost is not more than `4 / 3` of the Held-Karp LP objective. -/
theorem four_chains_tight_pair_four_thirds {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hpair : ∃ i j : Fin 4, i ≠ j ∧ FractionalCuts.cutWeight x (block i ∪ block j) = 2)
    (r : Σ k, W k) {c : (Σ k, W k) → (Σ k, W k) → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  obtain ⟨l, hl, hcost⟩ :=
    four_chains_tight_pair_lower hx ht hpair r hc h0 htri (m := 0)
      (fun u v _ => metric_nonneg hc h0 htri u v)
  exact ⟨l, hl, by linarith⟩

/-- Give a strict `4 / 3` tour limit on four tight chains with a tight pair of blocks.
Different vertices have positive distance. -/
theorem four_chains_tight_pair_four_thirds_strict {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hpair : ∃ i j : Fin 4, i ≠ j ∧ FractionalCuts.cutWeight x (block i ∪ block j) = 2)
    (r : Σ k, W k) {c : (Σ k, W k) → (Σ k, W k) → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hpos : ∀ u v, u ≠ v → 0 < c u v) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r <
        (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  let P : Finset ((Σ k, W k) × (Σ k, W k)) :=
    Finset.univ.filter fun q => q.1 ≠ q.2
  have h01 : (⟨(0 : Fin 4), (⊤ : W 0)⟩ : Σ k, W k) ≠ ⟨(1 : Fin 4), (⊤ : W 1)⟩ := by
    intro h
    have hfst : (0 : Fin 4) = 1 := congrArg Sigma.fst h
    exact (by decide : (0 : Fin 4) ≠ 1) hfst
  have hP : P.Nonempty :=
    ⟨(⟨0, ⊤⟩, ⟨1, ⊤⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩⟩
  obtain ⟨q₀, hq₀P, hq₀min⟩ := Finset.exists_min_image P (fun q => c q.1 q.2) hP
  have hq₀ne : q₀.1 ≠ q₀.2 := (Finset.mem_filter.mp hq₀P).2
  have hm_pos : 0 < c q₀.1 q₀.2 := hpos q₀.1 q₀.2 hq₀ne
  have hm : ∀ u v : Σ k, W k, u ≠ v → c q₀.1 q₀.2 ≤ c u v := fun u v huv =>
    hq₀min (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  obtain ⟨l, hl, hcost⟩ := four_chains_tight_pair_lower hx ht hpair r hc h0 htri hm
  exact ⟨l, hl, by linarith⟩

#print axioms four_chains_pair_cut_bound
#print axioms four_chains_tight_pair_lower
#print axioms four_chains_tight_pair_four_thirds
#print axioms four_chains_tight_pair_four_thirds_strict

end

end TightChain
