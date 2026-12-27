import LinkPaths.Disjoint

/-!
# Give each group distinct colors

Keep two edges in some groups and one in each other group.
There is room for k edges in reserve. Together the two counts
give a condition that depends only on the group sizes.
-/

namespace RailBridge.Precolor
open Finset Uniform
noncomputable section

variable {V E I J : Type} [Fintype E] [DecidableEq E] [DecidableEq I] [Fintype I]
    {g : E → V × V} {p : E → I} {D : Finset E}
    {A : J → Finset E} {R : Finset E}
variable [Fintype J]

omit [Fintype E] in
private theorem choose_reserve (K : Finset J)
    (hd : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j)
    (hs : ∀ j, 2 ≤ (A j).card) :
    ∃ R : Finset E, R.card + Fintype.card J + K.card ≤ (∑ j, (A j).card) ∧
      (∀ j ∈ K, (A j \ R).card = 2) ∧ ∀ j ∉ K, (A j \ R).card ≤ 1 := by
  classical
  let t (j : J) : ℕ := 1 + if j ∈ K then 1 else 0
  have ht (j : J) : t j ≤ (A j).card := by
    have := hs j
    unfold t
    split <;> omega
  choose X hx hc using fun j => exists_subset_card_eq (ht j)
  let R := univ.biUnion (fun j => A j \ X j)
  have he (j) : A j \ R = X j := by
    ext e
    constructor
    · intro h
      obtain ⟨ha,hr⟩ := mem_sdiff.mp h
      exact Classical.byContradiction fun hm => hr (mem_biUnion.mpr
        ⟨j,mem_univ _,mem_sdiff.mpr ⟨ha,hm⟩⟩)
    intro h
    refine mem_sdiff.mpr ⟨hx j h,?_⟩
    intro hn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
    obtain ⟨hi,hn'⟩ := mem_sdiff.mp hi
    obtain rfl := hd _ _ _ hi (hx j h)
    exact hn' h
  refine ⟨R,?_,fun j hj => by rw [he,hc]; simp [t,hj],
    fun j hj => by rw [he,hc]; simp [t,hj]⟩
  have hc' : (∑ j, (A j \ X j).card) + ∑ j, (X j).card = (∑ j, (A j).card) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => card_sdiff_add_card_eq_card (hx j)
  have ht' : ∑ j, (X j).card = Fintype.card J + K.card := by
    simp_rw [hc,t]
    rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter]
    simp
  rw [add_assoc,← ht',← hc']
  exact Nat.add_le_add_right card_biUnion_le _

variable [Fintype V] [DecidableEq V] [Nonempty I]

/-- At minimum cut 2k, a group can have any size from two to k.
Allow k edges above two per group. Count one less than the size of
each group against the second bound. -/
theorem groups
    (hk : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ (border g S).card)
    (hd : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j)
    (hs : ∀ j, 2 ≤ (A j).card ∧ (A j).card ≤ Fintype.card I)
    (hu : (∑ j, (A j).card) ≤ 2 * Fintype.card J + Fintype.card I)
    (hw : 2 * (∑ j, (A j).card) ≤ 2 * (Fintype.card J + Fintype.card I) +
      (Fintype.card I - 1) * min (Fintype.card I) 4) :
    ∃ q : E → I, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      ∀ j, Set.InjOn q (A j) := by
  classical
  let r := (∑ j, (A j).card) - (Fintype.card J + Fintype.card I)
  obtain ⟨K,_,he⟩ := exists_subset_card_eq (show r ≤ (univ : Finset J).card by
    rw [card_univ]; unfold r; omega)
  obtain ⟨R,hR,h₂,h₁⟩ := choose_reserve K hd (fun j => (hs j).1)
  unfold r at he
  obtain ⟨p,hp⟩ := reserve R hk (by omega)
  exact distinct K hp hd (fun j => (hs j).2) h₂ h₁ (by omega)

#print axioms groups

end
end RailBridge.Precolor
