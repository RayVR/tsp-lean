import GapPorts

/-!
# Sums for active ports and gaps

These theorems give sums for active ports, rails in `M`, gap costs and selected sides.
-/

namespace CircuitSwitch.Gaps

open Finset

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
  {C : Equiv.Perm (E × Bool)} {M : Finset E} {r : I × Fin 4 → E × Bool}
  {A : Type} [AddCommMonoid A]

omit [Fintype E] [DecidableEq E] in
private theorem sum_bool_pair (s : Finset E) (f : E × Bool → A) :
    (∑ e ∈ s, (f (e,false) + f (e,true))) = ∑ z ∈ s ×ˢ (univ : Finset Bool), f z := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, add_comm]

/-- The sum over all active ports is equal to the sum over both sides of each rail not in `M`. -/
theorem sum_active (h : Gaps C M r) (f : E × Bool → A) :
    (∑ i, ∑ k, f (r (i,k))) = ∑ e ∈ Mᶜ, (f (e,false) + f (e,true)) := by
  rw [← Fintype.sum_prod_type (fun u : I × Fin 4 => f (r u)), sum_bool_pair]
  refine Finset.sum_bij (fun u _ => r u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_product.mpr ⟨mem_compl.mpr (h.single u), mem_univ _⟩
  · intro u₁ _ u₂ _ hEq
    exact h.inj hEq
  · intro z hz
    obtain ⟨u, hu⟩ := (h.cover z).mp (mem_compl.mp (mem_product.mp hz).1)
    exact ⟨u, mem_univ u, hu⟩

omit [Fintype E] in
/-- The sum over ports in `M` after active ports is equal to the sum over both sides of each rail in `M`. -/
theorem sum_marked (h : Gaps C M r) (f : E × Bool → A) :
    (∑ i, ∑ k, if (C (r (i,k))).1 ∈ M then f (C (r (i,k))) else 0) =
      ∑ e ∈ M, (f (e,false) + f (e,true)) := by
  rw [← Fintype.sum_prod_type (fun u : I × Fin 4 =>
    if (C (r u)).1 ∈ M then f (C (r u)) else 0), ← Finset.sum_filter, sum_bool_pair]
  refine Finset.sum_bij (fun u _ => C (r u)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    exact mem_product.mpr ⟨(mem_filter.mp hu).2, mem_univ _⟩
  · intro u₁ _ u₂ _ hEq
    exact h.inj (C.injective hEq)
  · intro z hz
    have hM : z.1 ∈ M := (mem_product.mp hz).1
    obtain ⟨u, hu⟩ := h.marked z hM
    exact ⟨u, mem_filter.mpr ⟨mem_univ u, hu.symm ▸ hM⟩, hu⟩

/-- The sum of all gap costs is equal to the sum of weights on all ports. -/
theorem sum_cost (h : Gaps C M r) (w : E × Bool → A) :
    (∑ i, ∑ k, cost C M r w (i,k)) = ∑ z, w z := by
  simp only [cost, Finset.sum_add_distrib]
  rw [sum_active h w, sum_marked h w, Finset.sum_compl_add_sum]
  rw [Fintype.sum_prod_type (fun z : E × Bool => w z)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, add_comm]

omit [Fintype E] in
/-- The sum of weights on selected sides is equal to the sum of costs on selected gaps. -/
theorem sum_sides (h : Gaps C M r) (d : I → Bool) (w : E × Bool → A) :
    (∑ z ∈ sides C M r d, w z) =
      ∑ i, ∑ k, if useGap (d i) k then cost C M r w (i,k) else 0 := by
  have hdisj : Disjoint ((used d).image r)
      (((used d).filter fun z => (C (r z)).1 ∈ M).image (C ∘ r)) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases mem_image.mp hz₁ with ⟨u, _, rfl⟩
    rcases mem_image.mp hz₂ with ⟨v, hv, hEq⟩
    exact h.single u (hEq ▸ (mem_filter.mp hv).2)
  rw [sides, Finset.sum_union hdisj]
  rw [Finset.sum_image (fun _ _ _ _ hEq => h.inj hEq)]
  rw [Finset.sum_image (g := C ∘ r) (fun _ _ _ _ hEq => h.inj (C.injective hEq))]
  simp only [Function.comp_apply]
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  change (∑ u ∈ used d, cost C M r w u) = _
  rw [used, Finset.sum_filter, Fintype.sum_prod_type]

#print axioms sum_active
#print axioms sum_marked
#print axioms sum_cost
#print axioms sum_sides

end CircuitSwitch.Gaps

/-!
## Parity of the selected sides

Each active port occurs at one selected side.
A marked port occurs at zero sides or at two sides.
-/

namespace CircuitSwitch.Gaps

open Finset SquareAxes

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    {C : Equiv.Perm (E × Bool)} {M : Finset E} {r : I × Fin 4 → E × Bool}

theorem parity (h : Gaps C M r) (g : E → Bool) :
    Even (∑ i, ones (g ∘ rail r i)) := by
  classical
  have he := h.sum_active (fun z => bit (g z.1))
  change Even (∑ i, ∑ k, bit (g (r (i,k)).1))
  rw [he]
  exact even_sum _ (fun e _ => ⟨bit (g e), rfl⟩)

omit [Fintype I] [Fintype E] in
private theorem passage (h : Gaps C M r) (f : E × Bool → ZMod 2) (i : I) (k : Fin 4) :
    cost C M r (fun z => f z + f (C z)) (i,k) = f (r (i,k)) + f (r (i,k+1)) := by
  rw [cost,← h.next i k]
  by_cases hm : (C (r (i,k))).1 ∈ M
  · rw [if_pos hm,if_pos hm,add_assoc,← add_assoc (f (C (r (i,k)))) ,
      show f (C (r (i,k))) + f (C (r (i,k))) = 0 from
        (show ∀ z : ZMod 2, z+z=0 by decide) _,zero_add]
  rw [if_neg hm,if_neg hm,add_zero]

private theorem cycle (f : Fin 4 → ZMod 2) (b : Bool) :
    (∑ k, if useGap b k then f k + f (k+1) else 0) = ∑ k, f k := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  cases b
  · change 0 + (f 1 + f 2) + 0 + (f 3 + f 0) = _
    simp only [zero_add,add_zero]
    ac_rfl
  change f 0 + f 1 + 0 + (f 2 + f 3) + 0 = _
  simp only [add_zero,add_assoc]

theorem side_parity (h : Gaps C M r) (d : I → Bool) (f : E × Bool → ZMod 2) :
    (∑ z ∈ sides C M r d, (f z + f (C z))) =
      ∑ e ∈ Mᶜ, (f (e,false) + f (e,true)) := by
  classical
  rw [h.sum_sides,← h.sum_active]
  apply sum_congr rfl
  intro i _
  simp_rw [h.passage f]
  exact cycle (fun k => f (r (i,k))) (d i)

#print axioms parity
#print axioms side_parity

end CircuitSwitch.Gaps
