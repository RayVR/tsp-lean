import TourPermutation

/-!
A directed tour with a small number of nonarcs gives a large permitted cycle relation.
-/

namespace DirectedCharge

open Finset TSPRealTours SelectedCutTours TourDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The directed metric has unit permitted arcs and cost two on other nonloops. -/
def cost (A : V → V → Prop) (u v : V) : ℝ :=
  by classical exact if u=v then 0 else if A u v then 1 else 2

omit [Fintype V] in
theorem cost_zero (A : V → V → Prop) (u : V) : cost A u u = 0 := by
  simp [cost]

omit [Fintype V] in
theorem cost_pos (A : V → V → Prop) {u v : V} (huv : u ≠ v) :
    1 ≤ cost A u v := by
  simp only [cost,if_neg huv]
  split <;> norm_num

omit [Fintype V] in
private theorem cost_nonneg (A : V → V → Prop) (u v : V) : 0 ≤ cost A u v := by
  unfold cost
  split_ifs <;> norm_num

omit [Fintype V] in
theorem cost_triangle (A : V → V → Prop) (u v w : V) :
    cost A u w ≤ cost A u v + cost A v w := by
  by_cases huw : u=w
  · subst w
    rw [cost_zero]
    exact add_nonneg (cost_nonneg A u v) (cost_nonneg A v u)
  · by_cases huv : u=v
    · subst v
      rw [cost_zero,zero_add]
    · by_cases hvw : v=w
      · subst w
        rw [cost_zero,add_zero]
      · have hleft : cost A u w ≤ 2 := by simp [cost,huw]; split <;> norm_num
        have hright : 2 ≤ cost A u v + cost A v w := by
          have h₁ := cost_pos A huv
          have h₂ := cost_pos A hvw
          linarith
        exact hleft.trans hright

private def bad (A : V → V → Prop) (σ : Equiv.Perm V) : Finset V :=
  by classical exact univ.filter fun u => ¬A u (σ u)

private def dirty (A : V → V → Prop) (σ : Equiv.Perm V) : Finset V :=
  bad A σ ∪ (bad A σ).image σ

private def extracted (A : V → V → Prop) (σ : Equiv.Perm V) (u v : V) : Prop :=
  A u v ∧ σ u = v

omit [Fintype V] in
private theorem no_fixed {σ : Equiv.Perm V}
    (hconn : ∀ s : V → Bool, (∀ i, s (σ i)=s i) → ∀ i j, s i=s j)
    (x y : V) (hy : y ≠ x) : σ x ≠ x := by
  intro hx
  let s : V → Bool := fun z => decide (z=x)
  have hs : ∀ i, s (σ i)=s i := by
    intro i
    simp only [s,decide_eq_decide]
    constructor
    · intro hi
      apply σ.injective
      rw [hi,hx]
    · rintro rfl
      exact hx
  have h := hconn s hs x y
  simp [s,hy] at h

private theorem exists_ne_two (hcard : 3 ≤ Fintype.card V) (u v : V) :
    ∃ w, w ≠ u ∧ w ≠ v := by
  by_contra h
  push_neg at h
  have hsub : (univ : Finset V) ⊆ {u,v} := by
    intro w _
    by_cases hwu : w=u
    · simp [hwu]
    · simp [h w hwu]
  have hc := card_le_card hsub
  have hp : ({u,v} : Finset V).card ≤ 2 := card_insert_le u {v}
  simp only [card_univ] at hc
  omega

private theorem no_two_cycle {σ : Equiv.Perm V}
    (hconn : ∀ s : V → Bool, (∀ i, s (σ i)=s i) → ∀ i j, s i=s j)
    (hcard : 3 ≤ Fintype.card V) {x y : V} (hxy : x ≠ y) :
    ¬(σ x=y ∧ σ y=x) := by
  rintro ⟨hsx,hsy⟩
  obtain ⟨z,hzx,hzy⟩ := exists_ne_two hcard x y
  let s : V → Bool := fun w => decide (w=x ∨ w=y)
  have hs : ∀ i, s (σ i)=s i := by
    intro i
    simp only [s,decide_eq_decide]
    constructor
    · rintro (hi|hi)
      · right
        exact σ.injective (hi.trans hsy.symm)
      · left
        exact σ.injective (hi.trans hsx.symm)
    · rintro (rfl|rfl)
      · exact Or.inr hsx
      · exact Or.inl hsy
  have h := hconn s hs x z
  have hz : ¬(z=x ∨ z=y) := by tauto
  simp [s,hxy,hz] at h

/-- A tour gives a permitted relation on clean vertices. -/
theorem tour_reduction (A : V → V → Prop) (hcard : 3 ≤ Fintype.card V)
    {a : V} {l : List V} (ht : IsTour a l) :
    ∃ (D : Finset V) (R : V → V → Prop),
      (D.card : ℝ) ≤ 2*(pathCost (cost A) a l a - Fintype.card V) ∧
      (∀ u v, R u v → A u v) ∧
      (∀ u ∉ D, ∃! v, R u v) ∧
      (∀ v ∉ D, ∃! u, R u v) ∧
      (∀ u ∉ D, ∀ v ∉ D, R u v → ¬R v u) := by
  obtain ⟨σ,harcs,hconn,_⟩ := exists_perm_of_isTour a l ht
  have hne (u : V) : u ≠ σ u := by
    obtain ⟨w,hwu,_⟩ := exists_ne_two hcard u u
    exact (no_fixed hconn u w hwu).symm
  have harcset : (arcs a l a).toFinset = univ.image (fun u => (u,σ u)) := by
    ext ⟨u,v⟩
    simp only [List.mem_toFinset,harcs,mem_image,mem_univ,true_and,Prod.mk.injEq,
      exists_eq_left]
  have hpath : pathCost (cost A) a l a = ∑ u, cost A u (σ u) := by
    calc
      _ = ∑ e ∈ (arcs a l a).toFinset, cost A e.1 e.2 :=
        (sum_arcs_eq_pathCost (cost A) a l ht).symm
      _ = ∑ e ∈ univ.image (fun u => (u,σ u)), cost A e.1 e.2 := by rw [harcset]
      _ = _ := by
        rw [sum_image]
        intro u _ v _ h
        exact congrArg Prod.fst h
  have hcost (u : V) : cost A u (σ u) = 1 + if u ∈ bad A σ then 1 else 0 := by
    by_cases hA : A u (σ u)
    · simp [cost,bad,hne u,hA]
    · simp [cost,bad,hne u,hA]
      norm_num
  have hpath_bad : pathCost (cost A) a l a =
      Fintype.card V + ((bad A σ).card : ℝ) := by
    rw [hpath]
    calc
      _ = ∑ u : V, (1 + if u ∈ bad A σ then 1 else 0) :=
        sum_congr rfl fun u _ => hcost u
      _ = _ := by simp [sum_add_distrib]
  have hdirty : (dirty A σ).card ≤ 2*(bad A σ).card := by
    calc
      _ ≤ (bad A σ).card + ((bad A σ).image σ).card := card_union_le _ _
      _ ≤ (bad A σ).card + (bad A σ).card := Nat.add_le_add_left card_image_le _
      _ = _ := by omega
  refine ⟨dirty A σ,extracted A σ,?_,?_,?_,?_,?_⟩
  · rw [hpath_bad]
    norm_num
    exact_mod_cast hdirty
  · exact fun _ _ h => h.1
  · intro u hu
    have hub : u ∉ bad A σ := fun h => hu (mem_union_left _ h)
    refine ⟨σ u,⟨?_,rfl⟩,?_⟩
    · exact not_not.mp (by simpa [bad] using hub)
    · intro v hv
      exact hv.2.symm
  · intro v hv
    let u := σ.symm v
    have hu : u ∉ bad A σ := by
      intro hu
      apply hv
      apply mem_union_right
      exact mem_image.mpr ⟨u,hu,Equiv.apply_symm_apply σ v⟩
    have hAu : A u (σ u) := not_not.mp (by simpa [bad] using hu)
    have huv : σ u = v := Equiv.apply_symm_apply σ v
    refine ⟨u,⟨huv ▸ hAu,huv⟩,?_⟩
    intro w hw
    exact σ.injective (hw.2.trans (Equiv.apply_symm_apply σ v).symm)
  · intro u _ v _ huv hvu
    have huv' : u ≠ v := fun h => hne u (h.trans huv.2.symm)
    exact no_two_cycle hconn hcard huv' ⟨huv.2,hvu.2⟩

#print axioms cost_triangle
#print axioms tour_reduction

end

end DirectedCharge
