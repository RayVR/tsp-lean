import CycleMetric
import PermutationPoint
import MetricWalkBudget

/-!
# A fixed list of walks and tours for the cycle expansion

The unit paths are disjoint and cover all cities. Each cycle side has weight one half.
The four-thirds bound holds with one list of tours for all metrics.
-/

namespace CyclePorts

open Finset RailBridge RailBridge.Subdivision RailMixture FractionalCuts
open TourCertificate TSPRealTours

private theorem half_entries {W E : Type} [Fintype W] [DecidableEq W] [Fintype E]
    (r : W) (L : E → List W) (C : Equiv.Perm (E × Bool))
    {x : W → W → ℝ} (hx : SubtourFeasible x)
    (hval : ∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) (a b : W) :
    ∃ m : ℕ, (2 : ℝ) * x a b = m := by
  classical
  refine ⟨2 * (∑ j : RailEdge L, edgeUse a b (railEnds L j).1 (railEnds L j).2) +
    ∑ j, edgeUse a b (portCity r L j) (portCity r L (C j)),?_⟩
  have he (u v : W) : (edgeUse a b u v : ℝ) = edgeInd a b u v := by simp [edgeUse,edgeInd]
  have ht := sum_railEdges L (edgeInd a b) univ
  simp only [mem_univ,if_true] at ht
  rw [← CutObjectives.objective_edge_value hx.symm,hval _ (edgeInd_symm a b),← ht]
  simp only [portSum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,he]
  ring

/-- Fill unused capacity without a change to the number of walks. -/
theorem exact_of_budget {W E : Type} [Fintype W] [DecidableEq W] [Fintype E]
    (r : W) (L : E → List W) (C : Equiv.Perm (E × Bool))
    {x : W → W → ℝ} (hx : SubtourFeasible x)
    (hval : ∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2)
    {n : ℕ} (hn : 0 < n) (hw : WalkBudget x n) :
    ∃ F : Fin (3*n) → W → W → ℕ,
      (∀ j u v, F j u v = F j v u) ∧
      (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
      ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * n * x u v := by
  apply (walk_budget_iff_exact hn hx ?_).mp hw
  intro a b
  obtain ⟨m,hm⟩ := half_entries r L C hx hval a b
  refine ⟨2*n*m,?_⟩
  push_cast
  rw [← hm]
  ring

/-- A metric tour bound gives one list of walks with the required edge counts. -/
theorem expansion_of_bound {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (C : Equiv.Perm (E × Bool))
    (hd : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : E → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card)
    (r : W) (L : E → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W)
    (hm : ∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v z, c u z ≤ c u v + c v z) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤
        4/3 * ((∑ e, line c (L e)) + portSum r L C c / 2)) :
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  letI : Nonempty E := ⟨(hcover r).choose⟩
  obtain ⟨x,hx,hval⟩ := exists_factor_point r L hall hdisj hcover hL C hd h4
  have hden := half_entries r L C hx hval
  obtain ⟨q,hq,hw⟩ := walk_budget_of_metric r hx (d := 2) (by decide) hden (by
    intro c cs cz _ ct
    rw [hval c cs]
    exact hm c cs cz ct)
  have hp : 0 < 2 * q := by omega
  exact ⟨x,hx,hval,2*q,hp,hw.equalTours hcard r hp,exact_of_budget r L C hx hval hp hw⟩

variable {V E : Type} {k : ℕ} [NeZero k]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (p : (E × Bool) ≃ (V × Fin k))
    (C : Equiv.Perm (E × Bool))
    (hC : ∀ j, p (C j) = ((p j).1,(p j).2 + 1))

include hC

omit [DecidableEq E] in
/-- Each rail has a different successor, and each nonconstant cut crosses four or more sides. -/
theorem four_sides (hk : 4 ≤ k)
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (neighbors p v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card) :
    (∀ j, j.1 ≠ (C j).1) ∧
    ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun j : E × Bool => f j.1 ≠ f (C j).1).card := by
  constructor
  · intro j h1
    have hne : C j ≠ j := by
      intro heq
      have h0 : (p j).2 + 1 = (p j).2 := by simpa [heq] using (congrArg Prod.snd (hC j)).symm
      have h10 : (1 : Fin k) = 0 := by simpa using congrArg (· - (p j).2) h0
      have hk1 : k = 1 := Fin.one_eq_zero_iff.mp h10
      omega
    have h2 : (C j).2 = !j.2 := by
      cases hb : j.2 <;> cases hc : (C j).2 <;> simp_all [Prod.ext_iff]
    have hCj : C j = (j.1, !j.2) := Prod.ext h1.symm h2
    refine hn (p j).1 (mem_image.mpr ⟨(p j).2, mem_univ _, ?_⟩)
    unfold neighbor
    rw [Prod.mk.eta, Equiv.symm_apply_apply, ← hCj, hC]
  · intro f hf
    let g (x : V × Fin k) := f (p.symm x).1
    have hg (j) : g (p j) = f j.1 := by simp [g]
    apply circle_count p C hC (d := 2) f g hg
    let A (b : Bool) := univ.filter fun v => ∀ i, g (v, i) = b
    let X := univ.filter fun v => ∃ i j, g (v, i) ≠ g (v, j)
    have hlink (v : V) (i : Fin k) :
        let t := p.symm (v, i)
        g (p (t.1, !t.2)) = g (v, i) := by
      simp [g]
    by_contra hsmall
    have hx1 : X.card ≤ 1 := Nat.le_of_lt_succ (lt_of_not_ge hsmall)
    have hbig (b : Bool) : 4 ≤ (A b).card := by
      obtain ⟨e,he⟩ := both_colors f hf b
      let v₀ := (p (e, false)).1
      let v₁ := (p (e, true)).1
      have hv01 : v₀ ≠ v₁ := rail_distinct p hn e
      have hv₀ : v₀ ∈ A b ∪ X := full_or_split g (b := b) v₀ (p (e, false)).2 (by rw [Prod.mk.eta, hg, he])
      have hv₁ : v₁ ∈ A b ∪ X := full_or_split g (b := b) v₁ (p (e, true)).2 (by rw [Prod.mk.eta, hg, he])
      have hu_ex : ∃ u, u ∈ A b := by
        by_cases h0 : v₀ ∈ X
        · have h1 : v₁ ∉ X := fun h1 =>
            (by omega : ¬1 < X.card) (one_lt_card.mpr ⟨v₀, h0, v₁, h1, hv01⟩)
          exact ⟨v₁, (mem_union.mp hv₁).resolve_right h1⟩
        · exact ⟨v₀, (mem_union.mp hv₀).resolve_right h0⟩
      obtain ⟨u, hu⟩ := hu_ex
      have hsub : insert u (neighbors p u) ⊆ A b ∪ X := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_union_left _ hu
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hw
          let t := p.symm (u, i)
          exact full_or_split g (b := b) _ (p (t.1, !t.2)).2
            (by dsimp only [neighbor]; rw [Prod.mk.eta, hlink u i, (mem_filter.mp hu).2])
      have hcard : k + 1 ≤ (A b).card + X.card := by
        have h1 : (insert u (neighbors p u)).card = k + 1 := by
          rw [card_insert_of_not_mem (hn u), neighbors, card_image_of_injective _ (hi u),
            card_univ, Fintype.card_fin]
        calc
          k + 1 = (insert u (neighbors p u)).card := h1.symm
          _ ≤ (A b ∪ X).card := card_le_card hsub
          _ ≤ (A b).card + X.card := card_union_le (A b) X
      omega
    have h6 := separated_sites p hsep g (fun e => by simp [g]) hbig
    omega

#print axioms four_sides

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The walks have exact total edge counts. One list of tours suffices for all metrics. -/
theorem cycle_expansion (hk : 4 ≤ k)
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ neighbors p v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (neighbors p v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (hcut : Odd k → ∀ f : V → Bool, PathSubtour.Nonconstant f →
      k ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f)
    (r : W) (L : E → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hd,h4⟩ := four_sides p C hC hk hi hn hsep
  exact expansion_of_bound C hd h4 r L hall hdisj hcover hL hcard
    (cycle_four_thirds p C hC hk hi hn hg hsep hcut r L hcover hL)

#print axioms exact_of_budget
#print axioms expansion_of_bound
#print axioms cycle_expansion

end CyclePorts
