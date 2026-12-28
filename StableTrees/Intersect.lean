import StableTrees.Hall

/-!
# A supermodular bound on the discarded edges

Give each edge two names. One name selects it. The other discards it.
The selected edges must form a face. The discarded edges must have zero deficit.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {r : Finset E → ℕ}
    {T D U : Finset E} {P : Finset E → Prop} {k : ℕ}

def takeSide (b : Bool) (S : Finset (E × Bool)) := univ.filter fun e => (e,b) ∈ S

@[simp] theorem mem_take {S : Finset (E × Bool)} {b : Bool} {e : E} :
    e ∈ takeSide b S ↔ (e,b) ∈ S := by simp [takeSide]

@[simp] theorem take_insert (S : Finset (E × Bool)) (e : E) (b : Bool) :
    takeSide b (insert (e,b) S) = insert e (takeSide b S) := by
  ext
  simp

@[simp] theorem take_true (S : Finset (E × Bool)) (e : E) :
    takeSide true (insert (e,false) S) = takeSide true S := by ext; simp

@[simp] theorem take_false (S : Finset (E × Bool)) (e : E) :
    takeSide false (insert (e,true) S) = takeSide false S := by ext; simp

theorem side_erase (S : Finset (E × Bool)) (T : Finset E) (e : E) (b : Bool) :
    takeSide b S ⊆ T.erase e ↔ takeSide b S ⊆ T ∧ (e,b) ∉ S := by
  simp only [subset_iff, mem_erase, mem_take]
  constructor
  · intro h
    exact ⟨fun _ hx => (h hx).2,fun he => (h he).1 rfl⟩
  · rintro ⟨h,he⟩ x hx
    exact ⟨by rintro rfl; exact he hx,h hx⟩

/-- The chain criterion on the selected copy of the index set. -/
def Depth (P : Finset E → Prop) (T : Finset E) (k : ℕ) :=
  Fills (fun S => P (takeSide true S) ∧ takeSide true S ⊆ T ∧ takeSide false S ⊆ ∅) k

private def pair (P : Finset E → Prop) (r : Finset E → ℕ)
    (T D U : Finset E) (S : Finset (E × Bool)) :=
  P (takeSide true S) ∧ takeSide true S ⊆ T ∧ takeSide false S ⊆ U ∧
    r (D ∪ takeSide false S) = 0

private theorem discarded
    (hm : Monotone r)
    (hr : ∀ X Y, r X + r Y ≤ r (X ∪ Y) + r (X ∩ Y))
    {l : ℕ} (hp : Depth P T l)
    (h0 : r D = 0) (hd : Disjoint D U)
    (hk : k + r (D ∪ U) ≤ l + U.card) : Fills (pair P r T D U) k := by
  induction U using Finset.induction_on generalizing D k with
  | empty =>
    have hk' : k ≤ l := by simpa [h0] using hk
    have heq : pair P r T D ∅ =
        (fun S => P (takeSide true S) ∧ takeSide true S ⊆ T ∧ takeSide false S ⊆ ∅) := by
      ext S
      unfold pair
      exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h =>
        ⟨h.1,h.2.1,h.2.2,by simp [subset_empty.mp h.2.2,h0]⟩⟩
    rw [heq]
    exact Fills.mono hp hk'
  | @insert e U he ih =>
    by_cases hk0 : k = 0
    · subst k; exact fills_zero _
    obtain ⟨heD,hd⟩ := disjoint_insert_right.mp hd
    rw [union_insert,card_insert_of_not_mem he] at hk
    have heU : e ∉ D ∪ U := by simp [heD,he]
    by_cases hx : r (insert e (D ∪ U)) ≤ r (D ∪ U)
    · apply fills_cone (e,false)
      rintro S ⟨hs,ht,hu,hz⟩ hv
      have he' : takeSide false S ⊆ U := by
        rw [← erase_insert he,side_erase]
        exact ⟨hu,hv⟩
      have hsub : D ∪ takeSide false S ⊆ D ∪ U := union_subset_union Subset.rfl he'
      have h := hr (insert e (D ∪ takeSide false S)) (D ∪ U)
      rw [insert_union, union_eq_right.mpr hsub,
        show insert e (D ∪ takeSide false S) ∩ (D ∪ U) = D ∪ takeSide false S by
          ext x
          rw [mem_inter,mem_insert]
          exact ⟨fun a => a.1.resolve_left (fun q => heU (q ▸ a.2)),fun a => ⟨.inr a,hsub a⟩⟩] at h
      unfold pair
      rw [take_true,take_insert,union_insert]
      exact ⟨hs,ht,insert_subset_insert e he',by omega⟩
    have hdel : Fills (pair P r T D U) k := ih h0 hd (by omega)
    by_cases hn : r (insert e D) = 0
    · have hlink : Fills (pair P r T (insert e D) U) (k-1) :=
        ih hn (disjoint_insert_left.mpr ⟨he,hd⟩) (by
          rw [insert_union]
          have := Nat.not_le.mp hx
          omega)
      have del : (fun S => pair P r T D (insert e U) S ∧ (e,false) ∉ S) = pair P r T D U := by
        ext S
        unfold pair
        have hh := side_erase S (insert e U) e false
        rw [erase_insert he] at hh
        rw [hh]
        tauto
      have link : (fun S => pair P r T D (insert e U) (insert (e,false) S) ∧ (e,false) ∉ S) =
          pair P r T (insert e D) U := by
        ext S
        unfold pair
        rw [take_true,take_insert,union_insert,insert_union]
        have hh := side_erase S (insert e U) e false
        rw [erase_insert he] at hh
        rw [hh,insert_subset_iff]
        simp only [mem_insert_self,true_and]
        tauto
      apply fills_step (e,false)
      · rwa [del]
      · rwa [link]
      · intro S hs
        unfold pair at hs ⊢
        rw [take_true,take_insert] at hs
        exact ⟨hs.1,hs.2.1,(subset_insert _ _).trans hs.2.2.1,
          Nat.eq_zero_of_le_zero (by
            rw [← hs.2.2.2]
            exact hm (union_subset_union Subset.rfl (subset_insert _ _)))⟩
    · have heq : pair P r T D (insert e U) = pair P r T D U := by
        ext S
        unfold pair
        constructor
        · rintro ⟨a,b,c,d⟩
          have hnot : e ∉ takeSide false S := fun h => hn (Nat.eq_zero_of_le_zero (by
            rw [← d]
            exact hm (insert_subset (mem_union_right _ h) subset_union_left)))
          exact ⟨a,b,fun x h => (mem_insert.mp (c h)).resolve_left (by rintro rfl; exact hnot h),d⟩
        exact fun h => ⟨h.1,h.2.1,h.2.2.1.trans (subset_insert _ _),h.2.2.2⟩
      rwa [heq]


/-- A face can supply every required connection if its depth covers each deficit. -/
theorem meet (hm : Monotone r) (hr : ∀ X Y, r X + r Y ≤ r (X ∪ Y) + r (X ∩ Y))
    (h0 : r ∅ = 0) (hp : P ∅)
    (h : ∀ T, Depth P T (r T)) : ∃ S, P S ∧ r Sᶜ = 0 := by
  let ok (S : Finset (E × Bool)) := P (takeSide true S) ∧ r (takeSide false S) = 0
  have hempty (b : Bool) : takeSide b (∅ : Finset (E × Bool)) = ∅ := by ext; simp
  have hfill (T : Finset E) : Fills (over ok Prod.fst T) T.card := by
    have heq : over ok Prod.fst T = pair P r T ∅ T := by
      ext S
      have hsub : S.image Prod.fst ⊆ T ↔ takeSide true S ⊆ T ∧ takeSide false S ⊆ T := by
        constructor
        · exact fun hh => ⟨fun _ h1 => hh (mem_image_of_mem _ (mem_take.mp h1)),
            fun _ h1 => hh (mem_image_of_mem _ (mem_take.mp h1))⟩
        rintro ⟨ht,hf⟩ e he
        obtain ⟨⟨x,b⟩,hx,rfl⟩ := mem_image.mp he
        cases b
        · exact hf (mem_take.mpr hx)
        exact ht (mem_take.mpr hx)
      unfold over ok pair
      rw [hsub,empty_union]
      tauto
    rw [heq]
    exact discarded hm hr (h T) h0 (by simp) (by rw [empty_union,add_comm])
  obtain ⟨S,⟨ht,hf⟩,hs,_⟩ := hall (P := ok) (by simp [ok,hempty,hp,h0]) hfill
  refine ⟨takeSide true S,ht,Nat.eq_zero_of_le_zero ?_⟩
  rw [← hf]
  apply hm
  intro e he
  obtain ⟨⟨x,b⟩,hx,hxe⟩ := mem_image.mp (show e ∈ S.image Prod.fst by rw [hs]; exact mem_univ _)
  change x = e at hxe
  subst x
  cases b
  · exact mem_take.mpr hx
  exact ((mem_compl.mp he) (mem_take.mpr hx)).elim

end
end RailBridge.StableTrees
