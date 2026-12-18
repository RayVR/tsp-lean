import DirectedProjection
import Mathlib.Data.List.Perm.Basic

/-!
# A tour with a duplicate city

A zero-distance duplicate can follow its match at no cost.
-/

namespace TSPRealTours

private theorem zero_duplicate_edges {V : Type} (c : V → V → ℝ)
    (hs : ∀ i j, c i j = c j i) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    {v a : V} (hzero : c v a = 0) (x : V) :
    c v x = c a x := by
  have hav : c a v = 0 := by rw [hs, hzero]
  apply le_antisymm
  · have h := ht v a x
    linarith
  · have h := ht a v x
    linarith

private theorem insert_duplicate_path {V : Type} (c : V → V → ℝ)
    (hs : ∀ i j, c i j = c j i) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    {v a s t : V} (hzero : c v a = 0) (l : List V) (ha : a = s ∨ a ∈ l) :
    ∃ l' : List V, List.Perm l' (v :: l) ∧
      pathCost c s l' t = pathCost c s l t := by
  induction l generalizing s with
  | nil =>
      have has : a = s := ha.resolve_right (by simp)
      subst s
      refine ⟨[v], List.Perm.refl _, ?_⟩
      simp only [pathCost]
      have hav : c a v = 0 := by rw [hs, hzero]
      rw [hav, zero_add, zero_duplicate_edges c hs ht hzero]
  | cons b l ih =>
      by_cases has : a = s
      · subst s
        refine ⟨v :: b :: l, List.Perm.refl _, ?_⟩
        simp only [pathCost]
        have hav : c a v = 0 := by rw [hs, hzero]
        rw [hav, zero_add, zero_duplicate_edges c hs ht hzero]
      · have hal : a = b ∨ a ∈ l := by
          rcases ha with ha | ha
          · exact (has ha).elim
          simpa using ha
        obtain ⟨l', hp, hc⟩ := ih (s := b) hal
        refine ⟨b :: l', ?_, ?_⟩
        · exact (hp.cons b).trans (List.Perm.swap v b l)
        · simp only [pathCost]
          rw [hc]

/-- Add a zero-distance duplicate and keep the same tour cost. -/
theorem insert_duplicate_tour {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    {v a r : V} (hvr : v ≠ r) (hva : v ≠ a) (hzero : c v a = 0)
    (l : List {i : V // i ≠ v})
    (hl : IsTour (⟨r, Ne.symm hvr⟩ : {i : V // i ≠ v}) l) :
    ∃ l' : List V, IsTour r l' ∧
      pathCost c r l' r =
        pathCost (fun i j : {x : V // x ≠ v} ↦ c i.1 j.1)
          ⟨r, Ne.symm hvr⟩ l ⟨r, Ne.symm hvr⟩ := by
  let W := {i : V // i ≠ v}
  let p : W → V := fun i ↦ i.1
  let root : W := ⟨r, Ne.symm hvr⟩
  let paired : W := ⟨a, Ne.symm hva⟩
  have hamatch : paired = root ∨ paired ∈ l := hl.2.2 paired
  have ha : a = r ∨ a ∈ l.map p := by
    rcases hamatch with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (List.mem_map.mpr ⟨paired, h, rfl⟩)
  obtain ⟨l', hp, hcost⟩ := insert_duplicate_path c hs ht hzero (l.map p) ha
  have hmapNodup : (l.map p).Nodup := List.Nodup.map Subtype.val_injective hl.1
  have hvmap : v ∉ l.map p := by
    intro hv
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hv
    exact x.2 hx
  have hbaseNodup : (v :: l.map p).Nodup := by simpa using List.nodup_cons.mpr ⟨hvmap, hmapNodup⟩
  have hl'Nodup : l'.Nodup := hp.nodup_iff.mpr hbaseNodup
  have hrbase : r ∉ v :: l.map p := by
    simp only [List.mem_cons, List.mem_map, not_or]
    refine ⟨Ne.symm hvr, ?_⟩
    rintro ⟨x, hx, hxr⟩
    have : x = root := Subtype.ext hxr
    rw [this] at hx
    exact hl.2.1 hx
  have hrnot : r ∉ l' := by
    simpa [hp.mem_iff] using hrbase
  have hcover (x : V) : x = r ∨ x ∈ l' := by
    by_cases hxv : x = v
    · subst x
      exact Or.inr (hp.mem_iff.mpr (by simp))
    let y : W := ⟨x, hxv⟩
    rcases hl.2.2 y with hyr | hyl
    · exact Or.inl (congrArg Subtype.val hyr)
    · apply Or.inr
      apply hp.mem_iff.mpr
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hyl, rfl⟩)
  refine ⟨l', ⟨hl'Nodup, hrnot, hcover⟩, ?_⟩
  rw [hcost]
  exact DirectedProjection.pathCost_map p c root l root

#print axioms insert_duplicate_tour

end TSPRealTours
