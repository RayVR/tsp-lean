import ManyPairs.Split

/-!
# Cut supports before and after a split
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical symmDiff

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

omit [Fintype V] in
theorem lift_no_connector
    (v : J → V) (M : J → Finset E)
    (f : V ⊕ J → Bool) (A : Finset E)
    (h : (univ.filter fun e =>
      f (manySplit g v M e).1 ≠ f (manySplit g v M e).2) = A.image Sum.inl) :
    (univ.filter fun e => f (.inl (g e).1) ≠ f (.inl (g e).2)) = A := by
  have hconnector (j : J) : f (.inl (v j)) = f (.inr j) := by
    apply not_ne_iff.mp
    intro hj
    have hmemb : Sum.inr j ∈ univ.filter (fun e =>
        f (manySplit g v M e).1 ≠ f (manySplit g v M e).2) := by
      simpa [manySplit] using hj
    rw [h] at hmemb
    simp at hmemb
  have hvertex (e : E) (u : V) :
      f (manySplitVertex v M e u) = f (.inl u) := by
    unfold manySplitVertex
    split
    · next hn =>
      have hs := mem_filter.mp hn.choose_spec
      simpa [hs.2.1] using (hconnector hn.choose).symm
    · rfl
  ext e
  have he := congrArg (fun S : Finset (E ⊕ J) => Sum.inl e ∈ S) h
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  simpa [manySplit, hvertex] using he

omit [Fintype V] in
theorem lift_one_connector
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (f : V ⊕ J → Bool) (A : Finset E) (j : J)
    (h : (univ.filter fun e =>
      f (manySplit g v M e).1 ≠ f (manySplit g v M e).2) =
        insert (.inr j) (A.image Sum.inl)) :
    (univ.filter fun e => f (.inl (g e).1) ≠ f (.inl (g e).2)) = A ∆ M j := by
  have hconnector (k : J) :
      (f (.inl (v k)) ≠ f (.inr k)) ↔ k = j := by
    have hk := congrArg (fun S : Finset (E ⊕ J) => Sum.inr k ∈ S) h
    simpa [manySplit] using hk
  have hvertex_eq (e : E) (u : V) (hj : ¬(v j = u ∧ e ∈ M j)) :
      f (manySplitVertex v M e u) = f (.inl u) := by
    unfold manySplitVertex
    split
    · next hn =>
      have hs := (mem_filter.mp hn.choose_spec).2
      by_cases hkj : hn.choose = j
      · exact (hj (hkj ▸ hs)).elim
      · have hk : f (.inl (v hn.choose)) = f (.inr hn.choose) :=
          not_ne_iff.mp fun hne => hkj ((hconnector hn.choose).mp hne)
        simpa [hs.1] using hk.symm
    · rfl
  have hvertex_ne (e : E) (u : V) (hj : v j = u ∧ e ∈ M j) :
      f (manySplitVertex v M e u) ≠ f (.inl u) := by
    rw [(manySplitVertex_eq_inr_iff v M hd e u j).mpr hj]
    simpa [hj.1] using ((hconnector j).mpr rfl).symm
  have flip_left (a a' b : Bool) (ha : a' ≠ a) :
      (a ≠ b) ↔ ¬(a' ≠ b) := by
    cases a <;> cases a' <;> cases b <;> simp_all
  have flip_right (a b b' : Bool) (hb : b' ≠ b) :
      (a ≠ b) ↔ ¬(a ≠ b') := by
    cases a <;> cases b <;> cases b' <;> simp_all
  ext e
  simp only [mem_filter, mem_univ, true_and]
  have hphysical :
      (f (manySplitVertex v M e (g e).1) ≠
        f (manySplitVertex v M e (g e).2)) ↔ e ∈ A := by
    have he := congrArg (fun S : Finset (E ⊕ J) => Sum.inl e ∈ S) h
    simpa [manySplit] using he
  by_cases heM : e ∈ M j
  · have hs := (hm j).1 heM
    rw [CycleMidpoint.star_iff hl] at hs
    rcases hs with hs | hs
    · have hleft := hvertex_ne e (g e).1 ⟨hs.symm, heM⟩
      have hright := hvertex_eq e (g e).2 (fun hj' =>
        hl e (hs.trans hj'.1))
      rw [hright] at hphysical
      calc
        f (.inl (g e).1) ≠ f (.inl (g e).2) ↔
            ¬(f (manySplitVertex v M e (g e).1) ≠ f (.inl (g e).2)) :=
          flip_left _ _ _ hleft
        _ ↔ ¬e ∈ A := not_congr hphysical
        _ ↔ e ∈ A ∆ M j := by simp [mem_symmDiff, heM]
    · have hleft := hvertex_eq e (g e).1 (fun hj' =>
        hl e (hj'.1.symm.trans hs.symm))
      have hright := hvertex_ne e (g e).2 ⟨hs.symm, heM⟩
      rw [hleft] at hphysical
      calc
        f (.inl (g e).1) ≠ f (.inl (g e).2) ↔
            ¬(f (.inl (g e).1) ≠ f (manySplitVertex v M e (g e).2)) :=
          flip_right _ _ _ hright
        _ ↔ ¬e ∈ A := not_congr hphysical
        _ ↔ e ∈ A ∆ M j := by simp [mem_symmDiff, heM]
  · have hleft := hvertex_eq e (g e).1 (fun hj' => heM hj'.2)
    have hright := hvertex_eq e (g e).2 (fun hj' => heM hj'.2)
    rw [hleft, hright] at hphysical
    simpa [mem_symmDiff, heM] using hphysical

#print axioms lift_no_connector
#print axioms lift_one_connector

end RailBridge.Paired
