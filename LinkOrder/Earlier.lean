import LinkOrder.Requests
import PortStars.Spokes

/-!
# Add one vertex at a time to a region with a repair budget

A new vertex selects two links back to the current set.
Their other ends need not coincide.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {A B : Finset V} {v : V} {a b : E} {z : V → Bool}
variable {p : V → E → Bool} {U W : Finset V} {T : V → Finset E}

/-- From a given set, each proper enlargement, or the set itself,
admits a new vertex with the required pair of links. -/
def Grows (g : E → V × V) (p : V → E → Bool) (Z : Finset E) (S : Finset V) : Prop :=
  ∀ A, S ⊆ A → A ≠ univ → ∃ v ∉ A,
    2 ≤ (spokes g A v \ Z).card ∧
    ∃ a ∈ spokes g A v, ∃ b ∈ spokes g A v, a ≠ b ∧ p v a = p v b

theorem three_earlier (p : V → E → Bool)
    (h : ∀ A, S ⊆ A → A ≠ univ → ∃ v ∉ A, 3 ≤ (spokes g A v).card ∧
      2 ≤ (spokes g A v \ Z).card) : Grows g p Z S := by
  intro A hA hn
  obtain ⟨v,hv,he,hc⟩ := h A hA hn
  refine ⟨v,hv,hc,?_⟩
  apply exists_ne_map_eq_of_card_lt_of_maps_to (t := (univ : Finset Bool))
    (f := p v) _ (by simp)
  rw [card_univ,Fintype.card_bool]
  exact he

omit [Fintype V] in
theorem spoke_cross (hv : v ∉ A) : spokes g A v ⊆ across g (A ∪ {v}) A := by
  intro e he
  rcases spoke_ends hv he with ⟨ht,hw⟩|⟨ht,hw⟩ <;> simp [mem_across,ht,hw,hv]

omit [Fintype V] in
theorem CanPay.add (h : CanPay g p Z A U) (hv : v ∉ A)
    (ha : a ∈ spokes g A v) (hb : b ∈ spokes g A v) (hn : a ≠ b) (hp : p v a = p v b)
    (hc : 2 ≤ (spokes g A v \ Z).card) :
    CanPay g p Z (insert v A) (insert v U) := by
  have hr : Request g p v {a,b} := by
    refine ⟨insert_subset (mem_inter.mp ha).1 (singleton_subset_iff.mpr (mem_inter.mp hb).1),
      by rw [card_pair hn]; decide,?_⟩
    simp [hp]
  have hu := h.join (CanPay.single g p Z v) (disjoint_singleton_right.mpr hv)
    (mem_union_right _ (mem_singleton_self v)) (by simp [show v ∉ U from fun h' => hv (h.1 h')])
    hr (spoke_cross hv ha) (spoke_cross hv hb)
    (hc.trans (card_le_card (sdiff_subset_sdiff (spoke_cross hv) Subset.rfl)))
  rw [show A ∪ {v} = insert v A by ext; simp [or_comm],union_empty] at hu
  exact hu

theorem CanPay.grow (h : CanPay g p Z S U) (he : Grows g p Z S) :
    ∃ W, CanPay g p Z univ W := by
  let F := univ.filter fun A => S ⊆ A ∧ ∃ T, CanPay g p Z A T
  have hn : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,Subset.rfl,U,h⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image F card hn
  obtain ⟨hs,T,ht⟩ := (mem_filter.mp hA).2
  by_cases hu : A = univ
  · exact ⟨T,hu ▸ ht⟩
  obtain ⟨v,hv,hc,a,ha,b,hb,hn,hp⟩ := he A hs hu
  have hh : insert v A ∈ F := mem_filter.mpr ⟨mem_univ _,hs.trans (subset_insert _ _),
    _,ht.add hv ha hb hn hp hc⟩
  have := hmax _ hh
  rw [card_insert_of_not_mem hv] at this
  omega

#print axioms CanPay.grow

end
end RailBridge.SixBlock
