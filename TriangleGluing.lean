import TriangleCrossEdges
import TriangleAverage

/-!
# Three-block tour connection at factor four-thirds

This file connects three laws of connected parity graphs on `A`, `B`, and `C`.
In each state of `C`, one end connects to `A` and the other connects to `B`.
Tables `X`, `Y`, and `Z` each have total weight `1` and agree with the endpoint laws.
The proof uses `triangle_patterns` and `triangle_average` to give a tour at factor `4 / 3`.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

/-- Connect three parity laws on `A`, `B`, and `C` across cross tables `X`, `Y`, and `Z`.
Each positive state gives a connected graph with the stated endpoint parity.
The tour cost is not more than `4 / 3` of the total mean internal cost and cross cost. -/
theorem three_laws_four_thirds {A B C : Type}
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C]
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {EA : I → Type} {EB : J → Type} {EC : K → Type}
    [∀ i, Fintype (EA i)] [∀ j, Fintype (EB j)] [∀ k, Fintype (EC k)]
    (r : A ⊕ B ⊕ C)
    (c : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ)
    (hc_symm : ∀ u v, c u v = c v u)
    (hc_diag : ∀ u, c u u = 0)
    (hc_tri : ∀ u v w, c u w ≤ c u v + c v w)
    (p : I → ℝ) (gA : ∀ i, EA i → A × A) (a₀ a₁ : I → A)
    (q : J → ℝ) (gB : ∀ j, EB j → B × B) (b₀ b₁ : J → B)
    (s : K → ℝ) (gC : ∀ k, EC k → C × C) (z₀ z₁ : K → C)
    (X : A → C → ℝ) (Y : A → B → ℝ) (Z : B → C → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∑ k, s k = 1)
    (hX0 : ∀ u t, 0 ≤ X u t) (hX1 : (∑ u : A, ∑ t : C, X u t) = 1)
    (hY0 : ∀ u v, 0 ≤ Y u v) (hY1 : (∑ u : A, ∑ v : B, Y u v) = 1)
    (hZ0 : ∀ v t, 0 ≤ Z v t) (hZ1 : (∑ v : B, ∑ t : C, Z v t) = 1)
    (hrowA : ∀ u : A, (∑ t : C, X u t) + (∑ v : B, Y u v) = expectedEndpoint p a₀ a₁ u)
    (hrowB : ∀ v : B, (∑ t : C, Z v t) + (∑ u : A, Y u v) = expectedEndpoint q b₀ b₁ v)
    (hcolX : ∀ t : C, (∑ u : A, X u t) = ∑ k : K, if z₀ k = t then s k else 0)
    (hcolZ : ∀ t : C, (∑ v : B, Z v t) = ∑ k : K, if z₁ k = t then s k else 0)
    (hgA_conn : ∀ i, 0 < p i → ∀ f : A → Bool,
      (∀ e, f (gA i e).1 = f (gA i e).2) → ∀ u v, f u = f v)
    (hgA_par : ∀ i, 0 < p i → ∀ f : A → ZMod 2,
      (∑ e, (f (gA i e).1 + f (gA i e).2)) = f (a₀ i) + f (a₁ i))
    (hgB_conn : ∀ j, 0 < q j → ∀ f : B → Bool,
      (∀ e, f (gB j e).1 = f (gB j e).2) → ∀ u v, f u = f v)
    (hgB_par : ∀ j, 0 < q j → ∀ f : B → ZMod 2,
      (∑ e, (f (gB j e).1 + f (gB j e).2)) = f (b₀ j) + f (b₁ j))
    (hgC_conn : ∀ k, 0 < s k → ∀ f : C → Bool,
      (∀ e, f (gC k e).1 = f (gC k e).2) → ∀ u v, f u = f v)
    (hgC_par : ∀ k, 0 < s k → ∀ f : C → ZMod 2,
      (∑ e, (f (gC k e).1 + f (gC k e).2)) = f (z₀ k) + f (z₁ k)) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) *
          ((∑ i, p i * ∑ e, c (.inl (gA i e).1) (.inl (gA i e).2)) +
            (∑ j, q j * ∑ e, c (.inr (.inl (gB j e).1)) (.inr (.inl (gB j e).2))) +
            (∑ k, s k * ∑ e, c (.inr (.inr (gC k e).1)) (.inr (.inr (gC k e).2))) +
            (∑ u, ∑ t, X u t * c (.inl u) (.inr (.inr t))) +
            (∑ u, ∑ v, Y u v * c (.inl u) (.inr (.inl v))) +
            (∑ v, ∑ t, Z v t * c (.inr (.inl v)) (.inr (.inr t)))) := by
  classical
  let P : I → ℝ := fun i => ∑ e, c (.inl (gA i e).1) (.inl (gA i e).2)
  let Q : J → ℝ := fun j => ∑ e, c (.inr (.inl (gB j e).1)) (.inr (.inl (gB j e).2))
  let R : K → ℝ := fun k => ∑ e, c (.inr (.inr (gC k e).1)) (.inr (.inr (gC k e).2))
  let x : A → C → ℝ := fun u t => c (.inl u) (.inr (.inr t))
  let y : A → B → ℝ := fun u v => c (.inl u) (.inr (.inl v))
  let z : B → C → ℝ := fun v t => c (.inr (.inl v)) (.inr (.inr t))
  let suppA : Finset I := univ.filter fun i => 0 < p i
  let suppB : Finset J := univ.filter fun j => 0 < q j
  let suppC : Finset K := univ.filter fun k => 0 < s k
  have hsuppA_ne : suppA.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hzero : ∑ i, p i = 0 := sum_eq_zero fun i _ => by
      have hnot : ¬ 0 < p i := fun hp => by
        have hmem : i ∈ suppA := mem_filter.mpr ⟨mem_univ i, hp⟩
        simp [h] at hmem
      exact le_antisymm (not_lt.mp hnot) (hp0 i)
    linarith
  have hsuppB_ne : suppB.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hzero : ∑ j, q j = 0 := sum_eq_zero fun j _ => by
      have hnot : ¬ 0 < q j := fun hq => by
        have hmem : j ∈ suppB := mem_filter.mpr ⟨mem_univ j, hq⟩
        simp [h] at hmem
      exact le_antisymm (not_lt.mp hnot) (hq0 j)
    linarith
  have hsuppC_ne : suppC.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hzero : ∑ k, s k = 0 := sum_eq_zero fun k _ => by
      have hnot : ¬ 0 < s k := fun hs => by
        have hmem : k ∈ suppC := mem_filter.mpr ⟨mem_univ k, hs⟩
        simp [h] at hmem
      exact le_antisymm (not_lt.mp hnot) (hs0 k)
    linarith
  obtain ⟨iMin, hiMin_mem, hiMin⟩ := exists_min_image suppA P hsuppA_ne
  have hiMin_pos : 0 < p iMin := (mem_filter.mp hiMin_mem).2
  let mA : ℝ := P iMin
  have hmA : ∀ i, 0 < p i → mA ≤ P i := fun i hi =>
    hiMin i (mem_filter.mpr ⟨mem_univ i, hi⟩)
  obtain ⟨jMin, hjMin_mem, hjMin⟩ := exists_min_image suppB Q hsuppB_ne
  have hjMin_pos : 0 < q jMin := (mem_filter.mp hjMin_mem).2
  let mB : ℝ := Q jMin
  have hmB : ∀ j, 0 < q j → mB ≤ Q j := fun j hj =>
    hjMin j (mem_filter.mpr ⟨mem_univ j, hj⟩)
  obtain ⟨abMin, -, habMin⟩ :=
    exists_min_image (univ : Finset (A × B)) (fun uv => y uv.1 uv.2) univ_nonempty
  let aStar : A := abMin.1
  let bStar : B := abMin.2
  let d : ℝ := y aStar bStar
  have hd : ∀ u v, d ≤ y u v := fun u v => habMin (u, v) (mem_univ (u, v))
  obtain ⟨k₀, hk₀_mem⟩ := hsuppC_ne
  have hk₀_pos : 0 < s k₀ := (mem_filter.mp hk₀_mem).2
  let endA₀ : I → Bool → A := fun i o => if o then a₁ i else a₀ i
  let endA₁ : I → Bool → A := fun i o => if o then a₀ i else a₁ i
  let endB₀ : J → Bool → B := fun j o => if o then b₁ j else b₀ j
  let endB₁ : J → Bool → B := fun j o => if o then b₀ j else b₁ j
  let S : Finset (((I × I × Bool) × (J × J × Bool)) × (K × (B ⊕ C) × (A ⊕ C))) :=
    univ.filter fun cfg =>
      0 < p cfg.1.1.1 ∧ 0 < p cfg.1.1.2.1 ∧
      0 < q cfg.1.2.1 ∧ 0 < q cfg.1.2.2.1 ∧
      0 < s cfg.2.1
  have hS_ne : S.Nonempty :=
    ⟨⟨⟨⟨iMin, iMin, false⟩, ⟨jMin, jMin, false⟩⟩, ⟨k₀, .inl bStar, .inl aStar⟩⟩,
      mem_filter.mpr ⟨mem_univ _, hiMin_pos, hiMin_pos, hjMin_pos, hjMin_pos, hk₀_pos⟩⟩
  have hcfg : ∀ cfg : { cfg // cfg ∈ S },
      ∃ l, TSPRealTours.IsTour r l ∧
        3 * TSPRealTours.pathCost c r l r ≤
          2 * (P cfg.1.1.1.1 + P cfg.1.1.1.2.1 +
            Q cfg.1.1.2.1 + Q cfg.1.1.2.2.1 + 2 * R cfg.1.2.1) +
          chargeA c (endA₀ cfg.1.1.1.1 cfg.1.1.1.2.2) (endA₁ cfg.1.1.1.1 cfg.1.1.1.2.2)
            aStar bStar (z₀ cfg.1.2.1) cfg.1.2.2.1 +
          chargeB c aStar (endB₀ cfg.1.1.2.1 cfg.1.1.2.2.2) (endB₁ cfg.1.1.2.1 cfg.1.1.2.2.2)
            bStar (z₁ cfg.1.2.1) cfg.1.2.2.2 := by
    rintro ⟨⟨⟨⟨i, iP, oA⟩, ⟨j, jP, oB⟩⟩, ⟨k, tA, tB⟩⟩, hmem⟩
    obtain ⟨-, hi, hiP, hj, hjP, hk⟩ := mem_filter.mp hmem
    have hgA_par' : ∀ f : A → ZMod 2,
        (∑ e, (f (gA i e).1 + f (gA i e).2)) = f (endA₀ i oA) + f (endA₁ i oA) := by
      cases oA
      · exact hgA_par i hi
      · exact fun f => (hgA_par i hi f).trans (add_comm _ _)
    have hgB_par' : ∀ f : B → ZMod 2,
        (∑ e, (f (gB j e).1 + f (gB j e).2)) = f (endB₀ j oB) + f (endB₁ j oB) := by
      cases oB
      · exact hgB_par j hj
      · exact fun f => (hgB_par j hj f).trans (add_comm _ _)
    exact triangle_patterns
      (endA₀ i oA) (endA₁ i oA) aStar (endB₀ j oB) (endB₁ j oB) bStar (z₀ k) (z₁ k)
      tA tB c hc_symm hc_diag hc_tri r
      (gA i) (gA iP) (hgA_conn i hi) (hgA_conn iP hiP) hgA_par'
      (gB j) (gB jP) (hgB_conn j hj) (hgB_conn jP hjP) hgB_par'
      (gC k) (hgC_conn k hk) (hgC_par k hk)
  choose tourOf htour_is htour_cost using hcfg
  obtain ⟨cfgMin, -, hcfgMin⟩ :=
    exists_min_image S.attach (fun cfg => TSPRealTours.pathCost c r (tourOf cfg) r)
      (attach_nonempty_iff.mpr hS_ne)
  let L : ℝ := TSPRealTours.pathCost c r (tourOf cfgMin) r
  have hlocal : ∀ k, 0 < s k → ∀ u v φ ψ,
      0 < X u (z₀ k) → 0 < Z v (z₁ k) →
      SideOption p P a₀ a₁ x y mA d u φ →
      SideOption q Q b₀ b₁ z (fun v u => y u v) mB d v ψ →
      3 * L ≤ 4 * R k + 4 * x u (z₀ k) + 4 * z v (z₁ k) + 2 * φ + 2 * ψ := by
    intro k hk u v φ ψ _ _ hAopt hBopt
    have hsideA : ∃ i iP oA tA, 0 < p i ∧ 0 < p iP ∧
        2 * (P i + P iP) + chargeA c (endA₀ i oA) (endA₁ i oA) aStar bStar (z₀ k) tA ≤
          4 * x u (z₀ k) + 2 * φ := by
      obtain ⟨i, w, hi, hpair, hchoice⟩ := hAopt
      have hoA : ∃ oA : Bool, endA₀ i oA = u ∧ endA₁ i oA = w := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨false, rfl, rfl⟩
        · exact ⟨true, rfl, rfl⟩
      obtain ⟨oA, hu, hw⟩ := hoA
      rcases hchoice with ⟨vA, hvA⟩ | ⟨t, ht⟩
      · refine ⟨i, i, oA, .inl vA, hi, hi, ?_⟩
        rw [hu, hw]
        dsimp only [chargeA, x, y] at hvA ⊢
        linarith
      · refine ⟨i, iMin, oA, .inr t, hi, hiMin_pos, ?_⟩
        rw [hu, hw]
        have htk := ht (z₀ k)
        dsimp only [chargeA, mA, d, x, y] at htk ⊢
        linarith
    have hsideB : ∃ j jP oB tB, 0 < q j ∧ 0 < q jP ∧
        2 * (Q j + Q jP) + chargeB c aStar (endB₀ j oB) (endB₁ j oB) bStar (z₁ k) tB ≤
          4 * z v (z₁ k) + 2 * ψ := by
      obtain ⟨j, w', hj, hpair, hchoice⟩ := hBopt
      have hoB : ∃ oB : Bool, endB₀ j oB = v ∧ endB₁ j oB = w' := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨false, rfl, rfl⟩
        · exact ⟨true, rfl, rfl⟩
      obtain ⟨oB, hv, hw'⟩ := hoB
      rcases hchoice with ⟨uB, huB⟩ | ⟨t, ht⟩
      · refine ⟨j, j, oB, .inl uB, hj, hj, ?_⟩
        rw [hv, hw']
        dsimp only [chargeB, y, z] at huB ⊢
        linarith
      · refine ⟨j, jMin, oB, .inr t, hj, hjMin_pos, ?_⟩
        rw [hv, hw']
        have htk := ht (z₁ k)
        dsimp only [chargeB, mB, d, y, z] at htk ⊢
        linarith
    obtain ⟨i, iP, oA, tA, hi, hiP, hA_le⟩ := hsideA
    obtain ⟨j, jP, oB, tB, hj, hjP, hB_le⟩ := hsideB
    let cfg : { cfg // cfg ∈ S } :=
      ⟨⟨⟨⟨i, iP, oA⟩, ⟨j, jP, oB⟩⟩, ⟨k, tA, tB⟩⟩,
        mem_filter.mpr ⟨mem_univ _, hi, hiP, hj, hjP, hk⟩⟩
    have hmin : L ≤ TSPRealTours.pathCost c r (tourOf cfg) r := hcfgMin cfg (mem_attach S cfg)
    have hcost := htour_cost cfg
    dsimp only [cfg] at hcost
    linarith
  have h3L :=
    triangle_average p P a₀ a₁ q Q b₀ b₁ s R z₀ z₁ X Y Z x y z mA mB d L
      hp0 hp1 hq0 hq1 hs0 hs1 hX0 hX1 hY0 hY1 hZ0 hZ1 hrowA hrowB hcolX hcolZ
      hmA hmB hd hlocal
  refine ⟨tourOf cfgMin, htour_is cfgMin, ?_⟩
  change L ≤ _
  dsimp only [P, Q, R, x, y, z] at h3L
  linarith

#print axioms three_laws_four_thirds

end
end RailBridge
