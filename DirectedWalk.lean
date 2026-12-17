import DirectedEuler
import DirectedProjection
import TourPermutation

/-!
# Tours from Directed Walks

An Euler circuit projects to a tour without an increase in metric cost.
-/

namespace DirectedGap

open Finset TSPRealTours

noncomputable section

private theorem source_surjective {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [Nontrivial V]
    (g : E → V × V) (hspan : Spanning g (fun _ ↦ 1))
    (τ : Equiv.Perm E) (hτ : ∀ e, (g (τ e)).1 = (g e).2) :
    Function.Surjective (fun e ↦ (g e).1) := by
  intro v
  obtain ⟨w, hw⟩ := exists_ne v
  let f : V → Bool := fun u ↦ decide (u = v)
  have hf : ∃ u z, f u ≠ f z := by
    refine ⟨v, w, ?_⟩
    simp [f, hw]
  by_contra hn
  push_neg at hn
  have hzero : variation g (fun _ ↦ 1) f = 0 := by
    unfold variation
    apply sum_eq_zero
    intro e _
    have hs : (g e).1 ≠ v := hn e
    have ht : (g e).2 ≠ v := by
      rw [← hτ e]
      exact hn (τ e)
    simp [f, hs, ht]
  have htwo := hspan.2 f hf
  rw [hzero] at htwo
  omega

private theorem exists_edge_tour {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (τ : Equiv.Perm E)
    (hconn : ∀ x : E → Bool, (∀ e, x (τ e) = x e) → ∀ e f, x e = x f) :
    ∃ a l, IsTour a l ∧
      (SelectedCutTours.arcs a l a).toFinset = univ.image (fun e ↦ (e, τ e)) := by
  let G : Finset (E × E) := univ.image (fun e ↦ (e, τ e))
  have hfst : Set.InjOn Prod.fst (↑G : Set (E × E)) := by
    intro a ha b hb hab
    obtain ⟨e, _, rfl⟩ := mem_image.mp ha
    obtain ⟨f, _, rfl⟩ := mem_image.mp hb
    simp only [Prod.fst] at hab
    subst f
    rfl
  have hsnd : Set.InjOn Prod.snd (↑G : Set (E × E)) := by
    intro a ha b hb hab
    obtain ⟨e, _, rfl⟩ := mem_image.mp ha
    obtain ⟨f, _, rfl⟩ := mem_image.mp hb
    simp only [Prod.snd] at hab
    exact Prod.ext (τ.injective hab) hab
  have hfstImage : G.image Prod.fst = univ := by
    ext e
    simp [G]
  have hsndImage : G.image Prod.snd = univ := by
    ext e
    simp only [mem_image, mem_univ, iff_true]
    obtain ⟨a, ha⟩ := τ.surjective e
    refine ⟨(a, τ a), ?_, ha⟩
    simp [G]
  have hconnected : ∀ x : E → Bool,
      (∀ e ∈ G, x e.1 = x e.2) → ∀ e f, x e = x f := by
    intro x hx
    apply hconn x
    intro e
    exact (hx (e, τ e) (by simp [G])).symm
  let a : E := Classical.choice inferInstance
  obtain ⟨l, htour, harcs⟩ := TourDecomposition.exists_isTour_of_arcFinset
    G hfst hsnd hfstImage hsndImage hconnected a
  exact ⟨a, l, htour, by simpa [G] using harcs⟩

/-- A unit-weight spanning graph gives a tour with no more metric cost. -/
theorem spanning_tour {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nontrivial V] [Nonempty E]
    (c : V → V → ℝ) (_hdiag : ∀ u, c u u = 0)
    (_hnonneg : ∀ u v, 0 ≤ c u v)
    (htriangle : ∀ u v w, c u w ≤ c u v + c v w)
    (g : E → V × V) (hspan : Spanning g (fun _ ↦ 1)) :
    ∃ a l, IsTour a l ∧
      pathCost c a l a ≤ ∑ e, c (g e).1 (g e).2 := by
  obtain ⟨τ, hτ, hconn⟩ := directed_euler g hspan
  obtain ⟨a, z, htour, harcs⟩ := exists_edge_tour τ hconn
  let p : E → V := fun e ↦ (g e).1
  have hp : Function.Surjective p := source_surjective g hspan τ hτ
  obtain ⟨l, hl, hcost⟩ :=
    DirectedProjection.exists_shortcut_tour p hp c htriangle htour
  refine ⟨p a, l, hl, hcost.trans ?_⟩
  have hpath := TourDecomposition.sum_arcs_eq_pathCost
    (fun e f : E ↦ c (p e) (p f)) a z htour
  calc
    pathCost (fun e f : E ↦ c (p e) (p f)) a z a =
        ∑ q ∈ univ.image (fun e ↦ (e, τ e)), c (p q.1) (p q.2) := by
      rw [← hpath, harcs]
    _ = ∑ e, c (p e) (p (τ e)) := by
      rw [sum_image]
      intro e _ f _ hef
      exact congrArg Prod.fst hef
    _ ≤ ∑ e, c (g e).1 (g e).2 := by
      apply le_of_eq
      apply sum_congr rfl
      intro e _
      simp only [p]
      rw [hτ e]

private theorem spanning_of_bijection {V W : Type} [Fintype W]
    (p : W → V) (R : W → W) (hR : Function.Bijective R)
    (hcross : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      ∃ u, f (p u) ≠ f (p (R u))) :
    Spanning (fun u ↦ (p u, p (R u))) (fun _ ↦ 1) := by
  have hflux : ∀ f : V → Bool,
      flux (fun u ↦ (p u, p (R u))) (fun _ ↦ 1) f = 0 := by
    intro f
    let q : W → ℤ := fun u ↦ if f (p u) = true then 1 else 0
    have hsum : (∑ u, q (R u)) = ∑ u, q u :=
      Fintype.sum_bijective R hR _ _ fun _ ↦ rfl
    unfold flux
    simp only [Nat.cast_one, one_mul]
    calc
      (∑ u : W, ((if f (p u) = true then (1 : ℤ) else 0) -
          if f (p (R u)) = true then (1 : ℤ) else 0)) =
          ∑ u : W, (q u - q (R u)) := by simp [q]
      _ = 0 := by rw [sum_sub_distrib, hsum, sub_self]
  refine ⟨hflux, ?_⟩
  intro f hf
  obtain ⟨i, hi⟩ := hcross f hf
  let outgoing : ℕ := ∑ u, if f (p u) = true ∧ f (p (R u)) = false then 1 else 0
  let incoming : ℕ := ∑ u, if f (p u) = false ∧ f (p (R u)) = true then 1 else 0
  have hdir : outgoing = incoming := by
    have hz := hflux f
    have heq : flux (fun u ↦ (p u, p (R u))) (fun _ ↦ 1) f =
        (outgoing : ℤ) - incoming := by
      unfold flux outgoing incoming
      simp only [Nat.cast_one, one_mul]
      push_cast
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      cases hs : f (p u) <;> cases ht : f (p (R u)) <;> simp [hs, ht]
    rw [heq] at hz
    omega
  have hvariation : variation (fun u ↦ (p u, p (R u))) (fun _ ↦ 1) f =
      outgoing + incoming := by
    unfold variation outgoing incoming
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    cases hs : f (p u) <;> cases ht : f (p (R u)) <;> simp [hs, ht]
  have hpos : 1 ≤ variation (fun u ↦ (p u, p (R u))) (fun _ ↦ 1) f := by
    unfold variation
    have hone : (1 : ℕ) = if f (p i) ≠ f (p (R i)) then 1 else 0 := by simp [hi]
    calc
      1 = (if f (p i) ≠ f (p (R i)) then 1 else 0) := hone
      _ ≤ ∑ u, if f (p u) ≠ f (p (R u)) then 1 else 0 :=
        single_le_sum (s := univ)
          (f := fun u : W ↦ if f (p u) ≠ f (p (R u)) then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  rw [hvariation] at hpos ⊢
  omega

/-- A connected bijection on projected vertices gives a tour with no more metric cost. -/
theorem bijection_tour {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Nontrivial V]
    (c : V → V → ℝ) (hdiag : ∀ u, c u u = 0)
    (hnonneg : ∀ u v, 0 ≤ c u v)
    (htriangle : ∀ u v w, c u w ≤ c u v + c v w)
    (p : W → V) (hp : Function.Surjective p)
    (R : W → W) (hR : Function.Bijective R)
    (hcross : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      ∃ u, f (p u) ≠ f (p (R u))) :
    ∃ a l, IsTour a l ∧
      pathCost c a l a ≤ ∑ u, c (p u) (p (R u)) := by
  let v : V := Classical.choice inferInstance
  obtain ⟨w, _⟩ := hp v
  letI : Nonempty W := ⟨w⟩
  exact spanning_tour c hdiag hnonneg htriangle (fun u ↦ (p u, p (R u)))
    (spanning_of_bijection p R hR hcross)

#print axioms spanning_tour
#print axioms bijection_tour

end

end DirectedGap
