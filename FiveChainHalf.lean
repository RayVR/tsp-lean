import FiveUnique
import ExternalCount
import BundleDenominator
import FiveChainLabels
import PentagonExtreme

/-!
# Four thirds on five half-integral chains

A strict failure for real weights gives an extreme point with one tight pair.
The positive edges between those two blocks must use two or more vertices in each.
The extreme point has at most eleven external edges and a common denominator of four or six.
If the initial weights are half-integral, a tight pair gives the tour bound.
Without a tight pair, half-integrality gives one edge of weight one half between each pair.
This contradicts the restriction at the extreme point.
-/

namespace TightChain

open Finset FractionalCuts

/-- In a bundle of mass `1 / 2`, only one vertex of block `i` sends positive weight. -/
lemma half_mass_star
    {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (hh : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    {i j : I} (hm : bundleMass x i j = 1 / 2) :
    ∃ a : W i, ∀ u : W i, u ≠ a → ∀ v : W j, x ⟨i, u⟩ ⟨j, v⟩ = 0 := by
  have hex : ∃ a : W i, ∃ b : W j, x ⟨i, a⟩ ⟨j, b⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : bundleMass x i j = 0 := by
      unfold bundleMass
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => h u v
    linarith
  obtain ⟨a, b, hab_ne⟩ := hex
  have hab_pos : 0 < x ⟨i, a⟩ ⟨j, b⟩ :=
    lt_of_le_of_ne (hx.nonneg ⟨i, a⟩ ⟨j, b⟩) hab_ne.symm
  obtain ⟨n, hn⟩ := hh ⟨i, a⟩ ⟨j, b⟩
  have hn_pos : 0 < n := by
    exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
  have hab_ge : (1 / 2 : ℝ) ≤ x ⟨i, a⟩ ⟨j, b⟩ := by
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    linarith
  refine ⟨a, fun u hua v => ?_⟩
  let f : W i → ℝ := fun u' => ∑ v' : W j, x ⟨i, u'⟩ ⟨j, v'⟩
  have hf_nonneg : ∀ u' : W i, 0 ≤ f u' := fun u' =>
    Finset.sum_nonneg fun v' _ => hx.nonneg ⟨i, u'⟩ ⟨j, v'⟩
  have hfa : x ⟨i, a⟩ ⟨j, b⟩ ≤ f a :=
    Finset.single_le_sum (fun v' _ => hx.nonneg ⟨i, a⟩ ⟨j, v'⟩) (Finset.mem_univ b)
  have hfu : x ⟨i, u⟩ ⟨j, v⟩ ≤ f u :=
    Finset.single_le_sum (fun v' _ => hx.nonneg ⟨i, u⟩ ⟨j, v'⟩) (Finset.mem_univ v)
  have hsum : f a + ∑ u' ∈ Finset.univ.erase a, f u' = bundleMass x i j :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have hrest : f u ≤ ∑ u' ∈ Finset.univ.erase a, f u' :=
    Finset.single_le_sum (fun u' _ => hf_nonneg u')
      (Finset.mem_erase.mpr ⟨hua, Finset.mem_univ u⟩)
  have hnonneg : 0 ≤ x ⟨i, u⟩ ⟨j, v⟩ := hx.nonneg ⟨i, u⟩ ⟨j, v⟩
  linarith


variable {W : Fin 5 → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
variable {x c : (Σ i, W i) → (Σ i, W i) → ℝ}

/-- A strict failure persists with a unique tight pair. Its edges have no common endpoint. -/
theorem five_failure_unique_pair (hx : SubtourFeasible x)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ m, W m)) = 2)
    (r : Σ i, W i) (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hgap : ∀ l, TSPRealTours.IsTour r l →
      (4 / 3 : ℝ) * objective c x < TSPRealTours.pathCost c r l r) :
    ∃ y ∈ Set.extremePoints ℝ {z | SubtourFeasible z},
      objective c y ≤ objective c x ∧
      (∀ u v, 0 < y u v → 0 < x u v) ∧
      (∀ T, cutWeight x T = 2 → cutWeight y T = 2) ∧
      (∀ l, TSPRealTours.IsTour r l →
        (4 / 3 : ℝ) * objective c y < TSPRealTours.pathCost c r l r) ∧
      (((univ : Finset ((Σ i, W i) × (Σ i, W i))).filter
        (fun e => e.1.1 ≠ e.2.1 ∧ y e.1 e.2 ≠ 0)).card ≤ 22) ∧
      ((∀ u v, ∃ n : ℕ, 4 * y u v = n) ∨ (∀ u v, ∃ n : ℕ, 6 * y u v = n)) ∧
      ∃ i j : Fin 5, i ≠ j ∧ cutWeight y (armUnion W {i,j}) = 2 ∧
        (∀ S : Finset (Fin 5), 2 ≤ S.card → 2 ≤ Sᶜ.card →
          cutWeight y (armUnion W S) = 2 → S = {i, j} ∨ Sᶜ = {i, j}) ∧
        (∀ a : W i, ∃ u : W i, u ≠ a ∧ ∃ v : W j, 0 < y ⟨i,u⟩ ⟨j,v⟩) ∧
        (∀ b : W j, ∃ v : W j, v ≠ b ∧ ∃ u : W i, 0 < y ⟨i,u⟩ ⟨j,v⟩) := by
  obtain ⟨y, hy, hcost, hs, htight, ⟨i,j,hij,hp⟩, hg⟩ :=
    five_failure_tight_pair hx ht r hc h0 htri hgap
  have hf : SubtourFeasible y := hy.1
  have ht' := fun k (w : W k) => htight _ (ht k w)
  have hno (k l : Fin 5) (hkl : k ≠ l) (hpair : cutWeight y (armUnion W {k,l}) = 2) :
      ¬ ∃ a b : Fin 5, a ≠ b ∧ a ∉ ({k,l} : Finset (Fin 5)) ∧ b ∉ ({k,l} : Finset (Fin 5)) ∧
        cutWeight y (armUnion W {a,b}) = 2 := by
    rintro ⟨a,b,hab,ha,hb,hq⟩
    obtain ⟨L,hL,hle⟩ :=
      five_chains_disjoint_pairs hf ht' hkl hab ha hb hpair hq r hc h0 htri
    exact not_le_of_gt (hg L hL) hle
  have hspread (k l : Fin 5) (hkl : k ≠ l) (hpair : cutWeight y (armUnion W {k,l}) = 2)
      (a : W k) : ∃ u : W k, u ≠ a ∧ ∃ v : W l, 0 < y ⟨k,u⟩ ⟨l,v⟩ := by
    by_contra! h
    exact hno k l hkl hpair (star_forces_disjoint_pair hy ht' hkl hpair a
      (fun u hu v => le_antisymm (h u hu v) (hf.nonneg _ _)))
  have hu := unique_tight_union_five hf ht' hij hp (hno i j hij hp)
  refine ⟨y,hy,hcost,hs,htight,hg,?_,single_pair_denominator hy ht' hij hp hu,
    i,j,hij,hp,hu,hspread i j hij hp,?_⟩
  · letI : ∀ k, OrderBot (W k) := fun k =>
      { bot := univ.min' (univ_nonempty : (univ : Finset (W k)).Nonempty)
        bot_le := fun u => min'_le _ _ (mem_univ u) }
    refine le_trans (external_card_le hy ht' (fun _ : Unit => {i,j}) ?_) ?_
    · intro S hS hSc h2
      refine ⟨(), ?_⟩
      rcases hu S hS hSc h2 with hs' | hs'
      · exact Or.inl hs'
      · exact Or.inr (by rw [← hs', compl_compl])
    · have hcard := Finset.card_le_univ (univ.image (legPort (W := W)))
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
      rw [Fintype.card_unit]
      omega
  intro b
  obtain ⟨v,hv,u,hu⟩ := hspread j i hij.symm (by rwa [Finset.pair_comm]) b
  exact ⟨v,hv,u,by rwa [hf.symm]⟩

/-- For each half-integral point with five tight chains, a tour costs at most four thirds of its objective. -/
theorem five_chains_half (hx : SubtourFeasible x)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ m, W m)) = 2)
    (hh : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    (r : Σ i, W i) (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  by_contra! hg
  have hstrict := five_strict_unions hx (W := W) (fun i j hij hp => by
    obtain ⟨l,hl,hle⟩ := five_chains_half_pair hx ht hh hij hp r hc h0 htri
    exact not_le_of_gt (hg l hl) hle)
  obtain ⟨y,_,_,hs,_,_,_,_,i,j,hij,_,_,ha,_⟩ := five_failure_unique_pair hx ht r hc h0 htri hg
  obtain ⟨a,hstar⟩ := half_mass_star hx hh
    (bundleMass_eq_half_of_card_five (by simp) hx ht hh hstrict hij)
  obtain ⟨u,hu,v,hv⟩ := ha a
  exact (hs _ _ hv).ne' (hstar u hu v)

#print axioms half_mass_star
#print axioms five_failure_unique_pair
#print axioms five_chains_half

end TightChain
