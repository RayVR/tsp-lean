import StableTrees.Intersect

/-!
# Delete a face and fill its link

The terms that contain the face give a cycle on its link.
First fill this cycle. The remaining terms avoid the face.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section


open StableTrees
variable {E : Type} [Fintype E] [DecidableEq E]

variable {F S : Finset E} {P : Finset E → Prop} {k n : ℕ} {c d : Chains E}

def link (P : Finset E → Prop) (F S : Finset E) := P (F ∪ S) ∧ Disjoint F S

def onLink (F : Finset E) (c : Chains E) : Chains E := fun S =>
  if Disjoint F S then c (F ∪ S) else 0

def extend (F : Finset E) (d : Chains E) : Chains E := fun S =>
  if F ⊆ S then d (S \ F) else 0

theorem link_bd (F : Finset E) (c : Chains E) :
    bd (onLink F c) = onLink F (bd c) := by
  ext S
  by_cases hs : Disjoint F S
  · simp only [bd_apply,onLink,hs,if_true]
    refine sum_congr rfl fun x _ => ?_
    by_cases hf : x ∈ F <;> by_cases hu : x ∈ S <;>
      simp [hf,hu,disjoint_insert_right,hs,union_insert]
  have h (x : E) : ¬ Disjoint F (insert x S) := fun hd =>
    hs (Disjoint.mono_right (subset_insert _ _) hd)
  simp [bd_apply,onLink,h,hs]

omit [Fintype E] in
theorem on_extend (F : Finset E) (hd : Supported (link P F) n d) :
    onLink F (extend F d) = d := by
  ext S
  by_cases hs : Disjoint F S
  · have ha : (F ∪ S) \ F = S := by
      ext x
      have : x ∈ S → x ∉ F := fun h => disjoint_left.mp hs.symm h
      simp only [mem_sdiff,mem_union]
      tauto
    simp [onLink,hs,extend,subset_union_left,ha]
  have hv : d S = 0 := by_contra fun h => hs (hd S h).1.2
  simp [onLink,hs,hv]

omit [Fintype E] in
theorem ext_supported (hd : Supported (link P F) n d) :
    Supported P (F.card + n) (extend F d) := by
  intro S hS
  by_cases hf : F ⊆ S
  · obtain ⟨⟨hp,_⟩,he⟩ := hd (S \ F) (by simpa [extend,hf] using hS)
    rw [union_sdiff_of_subset hf] at hp
    have hds : Disjoint F (S \ F) := disjoint_left.mpr fun x hx hx' =>
      (mem_sdiff.mp hx').2 hx
    have hh := card_union_of_disjoint hds
    rw [union_sdiff_of_subset hf,he] at hh
    exact ⟨hp,hh⟩
  simp [extend,hf] at hS

theorem down_bd (hp : ∀ S T, S ⊆ T → P T → P S) (hc : Supported P (n+1) c) :
    Supported P n (bd c) := by
  intro S hs
  rw [bd_apply] at hs
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hs
  split at hx
  · exact (hx rfl).elim
  rename_i hn
  obtain ⟨h,he⟩ := hc _ hx
  rw [card_insert_of_not_mem hn] at he
  exact ⟨hp _ _ (subset_insert _ _) h,by omega⟩

/-- Delete all faces that contain a fixed set. -/
theorem fill_face (hp : ∀ S T, S ⊆ T → P T → P S)
    (hdel : Fills (fun S => P S ∧ ¬ F ⊆ S) k)
    (hl : Fills (link P F) (k-F.card)) : Fills P k := by
  intro n hn c hc h0
  by_cases h : F.card ≤ n
  · have hs : Supported (link P F) (n-F.card) (onLink F c) := by
      intro S hS
      by_cases hd : Disjoint F S
      · obtain ⟨hP,he⟩ := hc _ (show c (F ∪ S) ≠ 0 by simpa [onLink,hd] using hS)
        rw [card_union_of_disjoint hd] at he
        exact ⟨⟨hP,hd⟩,by omega⟩
      simp [onLink,hd] at hS
    obtain ⟨d,hd,hbd⟩ := hl _ (by omega) _ hs (by rw [link_bd,h0]; ext; simp [onLink])
    have he := ext_supported hd
    rw [show F.card + (n-F.card+1) = n+1 by omega] at he
    have hres : Supported (fun S => P S ∧ ¬ F ⊆ S) n (c + bd (extend F d)) := by
      intro S hS
      obtain ⟨hP,heq⟩ := hc.add (down_bd hp he) S hS
      refine ⟨⟨hP,fun hf => ?_⟩,heq⟩
      have he' : onLink F (bd (extend F d)) = onLink F c := by
        rw [← link_bd,on_extend F hd,hbd]
      have hds : Disjoint F (S \ F) := disjoint_left.mpr fun x hx hx' =>
        (mem_sdiff.mp hx').2 hx
      have hx := congrFun he' (S \ F)
      simp only [onLink,hds,if_true,union_sdiff_of_subset hf] at hx
      simp [hx,CharTwo.add_self_eq_zero] at hS
    obtain ⟨f,hf,hbf⟩ := hdel _ hn _ hres (by rw [bd_add,bd_bd,h0,add_zero])
    refine ⟨f + extend F d,(hf.mono fun _ h => h.1).add he,?_⟩
    rw [bd_add,hbf,add_assoc]
    ext
    simp [CharTwo.add_self_eq_zero]
  have h' : Supported (fun S => P S ∧ ¬ F ⊆ S) n c :=
    fun S hS => ⟨⟨(hc S hS).1,fun hf => h ((card_le_card hf).trans (hc S hS).2.le)⟩,(hc S hS).2⟩
  obtain ⟨d,hd,hbd⟩ := hdel _ hn _ h' h0
  exact ⟨d,hd.mono fun _ h => h.1,hbd⟩

#print axioms fill_face

end
end RailBridge.SparseCuts
