import AnchorLaw

/-!
# The vertices of a component

Each sample has a specified set of vertices in one component.
A partition into `k` parts has at most one defect for each part that this component misses.
-/

namespace RailBridge
open Finset

variable {V E I : Type} [DecidableEq V]

/-- One component of `S` contains the complement of `M`. -/
def ConnectedExcept (g : E → V × V) (S : Finset E) (M : Finset V) : Prop :=
  ∀ z : V → Bool, (∀ e ∈ S, z (g e).1 = z (g e).2) →
    ∀ u ∉ M, ∀ v ∉ M, z u = z v

variable [Fintype V] [Nonempty V] {g : E → V × V} {S : Finset E} {M : Finset V}

theorem ConnectedExcept.count (hc : ConnectedExcept g S M)
    (h f : V → V) (hs : ∀ e ∈ S, f (g e).1 = f (g e).2)
    (hf : ∀ v w, h v = h w → f v = f w) :
    (univ.image f).card - 1 ≤ ((univ.image h) \ ((univ \ M).image h)).card := by
  let a : V → V := f ∘ Function.invFun h
  have hsingle : ((univ \ M).image f).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have he := hc (fun w => decide (f u = f w)) (fun e he => by simp [hs e he])
      u (mem_sdiff.mp hu).2 v (mem_sdiff.mp hv).2
    simpa using he.symm
  have hsub : univ.image f ⊆ (univ \ M).image f ∪
      ((univ.image h) \ ((univ \ M).image h)).image a := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    by_cases hu : h u ∈ (univ \ M).image h
    · obtain ⟨v, hv, he⟩ := mem_image.mp hu
      exact mem_union_left _ (mem_image.mpr ⟨v, hv, hf v u he⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨h u,
        mem_sdiff.mpr ⟨mem_image_of_mem h (mem_univ u), hu⟩,
        hf _ _ Function.apply_invFun_apply⟩)
  have hh := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add hsingle card_image_le))
  omega

variable [Fintype I]
    {X : I → Finset E} {D : I → Finset V} {p : I → ℝ} {t : ℝ} {b : E → ℝ}

/-- A bound on the mean omitted mass at each vertex gives the repair budget. -/
theorem except_partition (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ i, ConnectedExcept g (X i) (D i))
    (hm : ∀ v, (∑ i, p i * (if v ∈ D i then (1:ℝ) else 0)) ≤ t)
    (hb : ∀ P : Finset E, ∀ h : V → V, (∀ e ∉ P, h (g e).1 = h (g e).2) →
      1 < (univ.image h).card → ((univ.image h).card : ℝ) * t ≤ ∑ e ∈ P, b e)
    (hn : ∀ e, 0 ≤ b e) :
    PartitionBounds (fun _ : I => g) X p b := by
  apply partition_of_map
  intro P h he f hf hco
  by_cases hcard : 1 < (univ.image h).card
  · have hm' := missing_mean h D p 0 t hp hm
    simp only [Nat.sub_zero] at hm'
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i))
      (hm'.trans (hb P h he hcard))
    exact Nat.cast_le.mpr ((hc i).count h (f i) (hf i) (hco i))
  · have hz (i : I) : (univ.image (f i)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      obtain ⟨w,_,rfl⟩ := mem_image.mp hy
      exact hco i _ _ (card_le_one.mp (le_of_not_gt hcard)
        _ (mem_image_of_mem h (mem_univ v)) _ (mem_image_of_mem h (mem_univ w)))
    simpa [fun i => Nat.sub_eq_zero_of_le (hz i)] using
      (sum_nonneg (s := P) (fun e _ => hn e))

#print axioms ConnectedExcept.count
#print axioms except_partition

end RailBridge
