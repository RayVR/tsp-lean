import SixBlocks.PortParity
import TripleLines.Passage

/-!
# Label classes in a prescribed row

All classes except a possible isolated city meet the density test.
Two such classes force an internal boundary of at least twelve.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A : Finset V} {Y : Type} [DecidableEq Y]
    {u : V} {c : Bool} {y : E → Bool}

omit [DecidableEq Y] in
private theorem dense (hg : Quartic g) (ht : Fits g S y u c)
    (b : Bool) (ha : A ⊆ S)
    (hf : ∀ e ∈ across g S A, e ∉ color y b)
    (hv : ∃ v ∈ A, v ≠ u ∨ b ≠ c) :
    ∃ U ⊆ A, U.Nonempty ∧ (across g S U).card ≤ 2 * U.card := by
  let U := A.filter fun v => 2 ≤ (star g v ∩ color y b).card
  have hsub : U ⊆ A := filter_subset _ _
  obtain ⟨v,hv,h⟩ := hv
  have hgood : v ∈ U := mem_filter.mpr ⟨hv,by
    by_contra! hh
    exact (not_and_or.mpr h) ((ht v (ha hv) b).2 hh)⟩
  refine ⟨U,hsub,⟨v,hgood⟩,?_⟩
  have closed (e) (hy : e ∈ color y b) (a) (hs : e ∈ star g a)
      (ha' : a ∈ A) : a ∈ U := by
    obtain ⟨n,hn⟩ := (ht a (ha ha') b).1
    have hp := card_pos.mpr (show (star g a ∩ color y b).Nonempty from
      ⟨e,mem_inter.mpr ⟨hs,hy⟩⟩)
    exact mem_filter.mpr ⟨ha',by omega⟩
  have he : across g S U ⊆ U.biUnion fun v => star g v \ color y b := by
    intro e he
    obtain ⟨hi,hb⟩ := mem_inter.mp he
    obtain ⟨hn,hend⟩ := mem_contacts.mp (border_contacts _ _ hb)
    have h₁ : e ∈ star g (g e).1 := star_ends.mpr ⟨hn,.inl rfl⟩
    have h₂ : e ∈ star g (g e).2 := star_ends.mpr ⟨hn,.inr rfl⟩
    have hmiss : e ∉ color y b := by
      intro hmem
      have heq : (g e).1 ∈ A ↔ (g e).2 ∈ A :=
        Classical.byContradiction fun h => hf e (mem_inter.mpr ⟨hi,mem_border.mpr h⟩) hmem
      exact mem_border.mp hb ⟨fun h => closed e hmem _ h₂ (heq.mp (hsub h)),
        fun h => closed e hmem _ h₁ (heq.mpr (hsub h))⟩
    rcases hend with h|h
    · exact mem_biUnion.mpr ⟨_,h,mem_sdiff.mpr ⟨h₁,hmiss⟩⟩
    exact mem_biUnion.mpr ⟨_,h,mem_sdiff.mpr ⟨h₂,hmiss⟩⟩
  refine ((card_le_card he).trans card_biUnion_le).trans ?_
  have hstep (v) (hv : v ∈ U) : (star g v \ color y b).card ≤ 2 := by
    have := (mem_filter.mp hv).2
    have hh := card_sdiff_add_card_inter (star g v) (color y b)
    rw [hg.degree] at hh
    omega
  simpa [mul_comm] using sum_le_sum hstep

private theorem indicator (a b : Y) (T : Finset Y) :
    (∑ t ∈ T, if ¬ (a = t ↔ b = t) then 1 else 0 : ℕ) ≤
      if a ≠ b then 2 else 0 := by
  by_cases h : a = b
  · simp [h]
  rw [if_pos h]
  have hc : T.filter (fun t => ¬ (a = t ↔ b = t)) ⊆ {a,b} := by
    intro i hi
    have := (mem_filter.mp hi).2
    simp only [mem_insert,mem_singleton]
    tauto
  rw [← card_filter]
  exact (card_le_card hc).trans_eq (card_pair h)

theorem label_bound (g : E → V × V) (S : Finset V) (f : V → Y) (T : Finset Y) :
    (∑ t ∈ T, (across g S (S.filter fun v => f v = t)).card) ≤
      2 * (inside g S ∩ changes g f).card := by
  have hs (t) : across g S (S.filter fun v => f v = t) =
      (inside g S).filter fun e => ¬ (f (g e).1 = t ↔ f (g e).2 = t) := by
    ext e
    by_cases hi : e ∈ inside g S
    · obtain ⟨h₁,h₂⟩ := mem_inside.mp hi
      simp [across,hi,mem_border,h₁,h₂]
    simp [across,hi]
  simp only [hs,card_filter]
  rw [sum_comm]
  refine (sum_le_sum (fun e _ => indicator (f (g e).1) (f (g e).2) T)).trans_eq ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  simp [changes,filter_filter,inter_filter]

/-- A row with more than one ordinary label pays six internal
edges per unit of deficit. A split at the exceptional city alone
pays all its internal edges. -/
theorem row_count (hg : Quartic g) (hs : Separated g S) (ht : Fits g S y u c)
    (b : Bool) (f : V → Y)
    (hf : ∀ e ∈ inside g S, e ∈ color y b → f (g e).1 = f (g e).2) :
    let d := (S.image f).card - 1
    let C := inside g S ∩ changes g f
    (6 * d ≤ C.card - 1 ∧ (0 < d → b ≠ c → 6 * d + 6 ≤ C.card)) ∨
      (b = c ∧ d = 1 ∧ across g S {u} ⊆ C) := by
  intro d C
  let U := S.filter fun v => v ≠ u ∨ b ≠ c
  let T := U.image f
  have hd : d ≤ T.card := by
    have h : S.image f ⊆ insert (f u) T := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      by_cases h : v = u
      · simp [h]
      exact mem_insert_of_mem (mem_image_of_mem f (mem_filter.mpr ⟨hv,.inl h⟩))
    have := (card_le_card h).trans (card_insert_le _ _)
    unfold d
    omega
  have he (h : b ≠ c) : T = S.image f := by simp [T,U,h]
  by_cases hw : 1 < T.card
  · left
    have hit (A : Finset V) (ha : A ⊆ S)
        (hm : ∀ e ∈ across g S A, e ∉ color y b)
        (hv : ∃ v ∈ A, v ∈ U) :
        ∃ Z ⊆ A, Z.Nonempty ∧ (across g S Z).card ≤ 2 * Z.card := by
      obtain ⟨v,hv,hu⟩ := hv
      exact dense hg ht b ha hm ⟨v,hv,(mem_filter.mp hu).2⟩
    have hrow (t) (ht : t ∈ T) :
        12 ≤ (across g S (S.filter fun v => f v = t)).card := by
      let A := S.filter fun v => f v = t
      have ha : A ⊆ S := filter_subset _ _
      obtain ⟨v,hv,hvt⟩ := mem_image.mp ht
      have hmiss (e) (h : e ∈ across g S A) : e ∉ color y b := by
        intro hy
        obtain ⟨hi,hb⟩ := mem_inter.mp h
        obtain ⟨h₁,h₂⟩ := mem_inside.mp hi
        exact mem_border.mp hb (by simp [A,h₁,h₂,hf e hi hy])
      have hmiss' (e) (h : e ∈ across g S (S \ A)) : e ∉ color y b := by
        intro hy
        obtain ⟨hi,hb⟩ := mem_inter.mp h
        obtain ⟨h₁,h₂⟩ := mem_inside.mp hi
        exact mem_border.mp hb (by simp [A,h₁,h₂,hf e hi hy])
      obtain ⟨s,hs',hst⟩ := exists_mem_ne hw t
      obtain ⟨w,hwu,rfl⟩ := mem_image.mp hs'
      have hw := (mem_filter.mp hwu).1
      exact hs.between A ha
        (hit _ ha hmiss ⟨v,mem_filter.mpr ⟨(mem_filter.mp hv).1,hvt⟩,hv⟩)
        (hit _ sdiff_subset hmiss' ⟨w,by simp [A,hw,hst],hwu⟩)
    have hle := (sum_le_sum hrow).trans (label_bound g S f T)
    rw [sum_const,smul_eq_mul] at hle
    change T.card * 12 ≤ 2 * C.card at hle
    refine ⟨?_,fun h h' => ?_⟩
    · by_cases hh : S.image f ⊆ T
      · have := card_le_card hh
        unfold d
        omega
      obtain ⟨t,ht,hn⟩ := not_subset.mp hh
      obtain ⟨v,hv,hv'⟩ := mem_image.mp ht
      have hne : S.filter (fun x => f x = t) ≠ S := by
        obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by omega)
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
        intro h
        have hx' : x ∈ S.filter (fun x => f x = t) := h.symm ▸ (mem_filter.mp hx).1
        exact hn (mem_image.mpr ⟨x,hx,(mem_filter.mp hx').2⟩)
      have hw' := hs.three (filter_subset _ _) ⟨v,mem_filter.mpr ⟨hv,hv'⟩⟩ hne
      have hall := label_bound g S f (insert t T)
      rw [sum_insert hn] at hall
      have hb := sum_le_sum hrow
      rw [sum_const,smul_eq_mul] at hb
      unfold C
      omega
    unfold d at h ⊢
    rw [he h'] at hle
    omega
  by_cases h : d = 0
  · left
    simp [h]
  right
  have hb : b = c := by
    by_contra hn
    rw [he hn] at hw
    unfold d at h
    omega
  refine ⟨hb,by omega,?_⟩
  have hnu (x) (hx : x ∈ S) (hne : x ≠ u) : f x ≠ f u := by
    intro hxu
    have hsub : S.image f ⊆ T := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      by_cases he : a = u
      · rw [he,← hxu]
        exact mem_image_of_mem f (mem_filter.mpr ⟨hx,.inl hne⟩)
      exact mem_image_of_mem f (mem_filter.mpr ⟨ha,.inl he⟩)
    have := card_le_card hsub
    unfold d at h
    omega
  intro e he
  obtain ⟨hi,hb⟩ := mem_inter.mp he
  obtain ⟨h₁,h₂⟩ := mem_inside.mp hi
  have hne := mem_border.mp hb
  simp only [mem_singleton] at hne
  refine mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  by_cases h : (g e).1 = u
  · rw [h]
    exact (hnu _ h₂ (by tauto)).symm
  rw [show (g e).2 = u by tauto]
  exact hnu _ h₁ h

#print axioms row_count

end
end RailBridge.SixBlock
