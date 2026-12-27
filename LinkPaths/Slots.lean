import LinkPaths.Auxiliary

/-!
# All colors on two parts

The two parts of a set have at most k links each. If the total
reaches k, require all colors on the set. Add one new group for
the empty positions of those two parts.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {E J K : Type} [DecidableEq E] [Fintype J]
    {k : ℕ} {A : J × Bool → Finset E} {Z : K → Finset E}

/-- One auxiliary vertex for each two parts makes all colors
appear on those parts if the total size reaches k. -/
theorem SlotRule.paired
    (ha : ∀ i, (A i).card ≤ k)
    (hd : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j) :
    SlotRule (fun c : E → Fin k => (∀ i, Set.InjOn c (A i)) ∧
      ∀ j, k ≤ (A (j,false)).card + (A (j,true)).card →
        (A (j,false) ∪ A (j,true)).image c = univ) := by
  let n (j : J) := (A (j,false)).card + (A (j,true)).card
  let d (i : J × Bool) := if k ≤ n i.1 then k - (A i).card else 0
  have aux (j) : ∃ X Y : Finset (Fin k),
      X.card = d (j,false) ∧ Y.card = d (j,true) ∧ Disjoint X Y := by
    have hb : d (j,false) + d (j,true) ≤ k := by
      have := ha (j,false)
      have := ha (j,true)
      simp only [d,n]
      split <;> omega
    obtain ⟨X,_,hx⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k)))
      (n := d (j,false)) (by rw [card_univ,Fintype.card_fin]; omega)
    obtain ⟨Y,h,hY⟩ := exists_subset_card_eq (s := Xᶜ)
      (n := d (j,true)) (by rw [card_compl,hx,Fintype.card_fin]; omega)
    exact ⟨X,Y,hx,hY,disjoint_left.mpr (fun _ hu hv => mem_compl.mp (h hv) hu)⟩
  choose X Y hx hy h using aux
  let D (i : J × Bool) := if i.2 then Y i.1 else X i.1
  have hc : ∀ i, (D i).card = d i := by
    rintro ⟨j,b⟩
    cases b <;> simp [D,hx,hy]
  have he : ∀ i j : J × Bool, i.1 = j.1 → ∀ e ∈ D i, e ∈ D j → i = j := by
    rintro ⟨i,b⟩ ⟨j,t⟩ (h₁ : i = j) e hu hv
    subst j
    cases b <;> cases t
    · rfl
    · exact (disjoint_left.mp (h i) hu hv).elim
    · exact (disjoint_left.mp (h i) hv hu).elim
    rfl
  refine SlotRule.parts Prod.fst A D ?_ hd he ?_
  · intro i
    rw [hc]
    have := ha i
    unfold d
    split <;> omega
  intro c u hu hi hv
  refine ⟨hi,?_⟩
  intro j hn
  apply eq_univ_of_forall
  intro r
  by_contra hm
  have missing (b : Bool) : ∃ a ∈ D (j,b), u j a = r := by
    have hh : Disjoint ((A (j,b)).image c) ((D (j,b)).image (u j)) := by
      apply disjoint_left.mpr
      intro i h₁ h₂
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h₁
      obtain ⟨e,ht,he⟩ := mem_image.mp h₂
      exact hv _ _ ha _ ht he.symm
    have hall : (A (j,b)).image c ∪ (D (j,b)).image (u j) = univ := by
      apply eq_univ_of_card
      rw [card_union_of_disjoint hh,card_image_of_injOn (hi _),
        card_image_of_injective _ (hu _),hc,Fintype.card_fin]
      simp only [d,if_pos (show k ≤ n j from hn)]
      exact Nat.add_sub_of_le (ha _)
    have hr := mem_univ r
    rw [← hall] at hr
    rcases mem_union.mp hr with ht|ht
    · refine (hm ?_).elim
      rw [image_union]
      cases b
      · exact mem_union_left _ ht
      exact mem_union_right _ ht
    exact mem_image.mp ht
  obtain ⟨x,h₁,h₂⟩ := missing false
  obtain ⟨y,h₃,h₄⟩ := missing true
  obtain rfl := hu j (h₂.trans h₄.symm)
  exact disjoint_left.mp (h j) h₁ h₃

/-- Each part and each external group has distinct colors.
Each pair of parts of total size at least k uses all colors. -/
theorem fill_slots [Fintype E] (hk : 0 < k)
    (ha : ∀ i, (A i).card ≤ k) (hz : ∀ j, (Z j).card ≤ k)
    (hd : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j)
    (he : ∀ i j, ∀ e ∈ Z i, e ∈ Z j → i = j) :
    ∃ c : E → Fin k, (∀ i, Set.InjOn c (A i)) ∧ (∀ j, Set.InjOn c (Z j)) ∧
      ∀ j, k ≤ (A (j,false)).card + (A (j,true)).card →
        (A (j,false) ∪ A (j,true)).image c = univ := by
  obtain ⟨c,⟨hi,hu⟩,hZ⟩ := (SlotRule.paired ha hd).simultaneous hk hz he
  exact ⟨c,hi,hZ,hu⟩

#print axioms fill_slots

end
end RailBridge.Precolor
