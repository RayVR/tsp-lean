import DirectedTriples
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Distinct centers for triples of unit weight

Each vertex belongs to three triples. A matching assigns one center to
each triple. From each center draw arcs to the other two vertices.
-/

namespace FractionalCuts
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A perfect matching assigns each vertex to a triple that contains it. -/
theorem triple_centers (C : Finset (Finset V))
    (hs : ∀ T ∈ C, T.card = 3)
    (hv : ∀ v, (C.filter fun T => v ∈ T).card = 3) :
    ∃ h : V ≃ ↥C, ∀ v, v ∈ (h v).val := by
  let R (v : V) := C.filter fun T => v ∈ T
  let r (v : V) (T : Finset V) := v ∈ T
  have hcard : Fintype.card V = Fintype.card ↥C := by
    have h := card_mul_eq_card_mul r (s := univ) (t := C)
      (m := 3) (n := 3) (fun v _ => hv v) (by
        intro T hT
        simpa [bipartiteBelow,r] using hs T hT)
    rw [card_univ] at h
    rw [Fintype.card_coe]
    omega
  have hall (A : Finset V) : A.card ≤ (A.biUnion R).card := by
    suffices h : A.card * 3 ≤ (A.biUnion R).card * 3 by omega
    refine card_mul_le_card_mul r (fun v hv' => ?_) (fun T hT => ?_)
    · rw [← hv v]
      refine card_le_card fun T ht => mem_filter.mpr ⟨?_,(mem_filter.mp ht).2⟩
      exact mem_biUnion.mpr ⟨v,hv',ht⟩
    obtain ⟨v,_,hv'⟩ := mem_biUnion.mp hT
    rw [← hs T (mem_filter.mp hv').1]
    exact card_le_card fun u hu => (mem_filter.mp hu).2
  obtain ⟨h,hi,hm⟩ := (all_card_le_biUnion_card_iff_exists_injective R).mp hall
  let f : V → ↥C := fun v => ⟨h v,(mem_filter.mp (hm v)).1⟩
  have hf : Function.Injective f := fun _ _ e => hi (congrArg Subtype.val e)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩),
    fun v => (mem_filter.mp (hm v)).2⟩

omit [Fintype V] in
private theorem split_row (i : V) (T : Finset V) (hT : T.card = 3) (hi : i ∈ T) :
    ∃ a b, (i ≠ a ∧ i ≠ b ∧ a ≠ b) ∧ T = {i,a,b} := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp
    (show (T.erase i).card = 2 by rw [card_erase_of_mem hi,hT])
  have hn : i ∉ ({a,b} : Finset V) := by rw [← he]; simp
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨a,b,⟨hn.1,hn.2,hab⟩,by rw [← he,insert_erase hi]⟩

private theorem two_incoming {C : Finset (Finset V)}
    (hv : ∀ v, (C.filter fun T => v ∈ T).card = 3)
    (h : V ≃ ↥C) (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i)
    (hr : ∀ i, (h i).val = {i, f i, g i}) (v : V) :
    (univ.filter fun i => f i = v).card + (univ.filter fun i => g i = v).card = 2 := by
  have hsum : (∑ i : V, if v ∈ (h i).val then (1:ℕ) else 0) = 3 := by
    rw [sum_boole,← hv v]
    apply card_bij (fun i _ => (h i).val)
    · exact fun i hi => mem_filter.mpr ⟨(h i).property,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ e => h.injective (Subtype.ext e)
    · intro T hT
      obtain ⟨ht,hm⟩ := mem_filter.mp hT
      obtain ⟨i,hi⟩ := h.surjective ⟨T,ht⟩
      exact ⟨i,by simp [hi,hm],by simp [hi]⟩
  have hterm (i) : (if v ∈ (h i).val then (1:ℕ) else 0) =
      (if i = v then 1 else 0) + (if f i = v then 1 else 0) +
      (if g i = v then 1 else 0) := by
    obtain ⟨hi,hj,hij⟩ := hd i
    rw [hr]
    by_cases e : v = i
    · subst v
      simp [hi.symm,hj.symm]
    by_cases e' : v = f i
    · subst v
      simp [hi,hij.symm]
    by_cases e'' : v = g i
    · subst v
      simp [hj,hij]
    simp [e,e',e'',Ne.symm e,Ne.symm e',Ne.symm e'']
  simp_rw [hterm] at hsum
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,sum_boole] at hsum
  have he : (univ.filter fun i => i = v) = {v} := by ext; simp
  simp only [he,card_singleton,Nat.cast_id] at hsum
  omega

/-- After the deletion of `r`, each nonempty strict subset has an outgoing arc. -/
private theorem survives_deletion {C : Finset (Finset V)}
    (hsparse : ∀ A : Finset V, 2 ≤ A.card → A ≠ univ →
      (C.filter fun T => T ⊆ A).card + 2 ≤ A.card)
    (h : V ≃ ↥C) (f g : V → V)
    (hr : ∀ i, (h i).val = {i, f i, g i}) (r : V) (S : Finset V)
    (hs : S.Nonempty) (ht : S ⊂ univ.erase r) :
    ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r) := by
  have hnr : r ∉ S := fun e => (mem_erase.mp (ht.1 e)).1 rfl
  have hsize : (insert r S).card = S.card + 1 := card_insert_of_not_mem hnr
  have hp : insert r S ≠ univ := by
    intro he
    apply ht.2
    rw [← he,erase_insert hnr]
  have hcap := hsparse (insert r S) (by have := card_pos.mpr hs; omega) hp
  by_contra! hn
  have hs' : S.card ≤ (C.filter fun T => T ⊆ insert r S).card := by
    apply card_le_card_of_injOn (fun i => (h i).val)
    · intro i hi
      have hi' : i ∈ S := hi
      refine mem_filter.mpr ⟨(h i).property,?_⟩
      rw [hr]
      have hfi : f i ∈ insert r S := by
        by_cases hf : f i ∈ S
        · exact mem_insert_of_mem hf
        exact mem_insert.mpr (Or.inl ((hn i hi').1 hf))
      have hgi : g i ∈ insert r S := by
        by_cases hg : g i ∈ S
        · exact mem_insert_of_mem hg
        exact mem_insert.mpr (Or.inl ((hn i hi').2 hg))
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_insert_of_mem hi',hfi,hgi⟩
    exact fun _ _ _ _ e => h.injective (Subtype.ext e)
  omega

/-- Each family of unit triples has a representation by two successors.
The arcs keep strong connectivity after deletion of one vertex. -/
theorem unit_orientation (C : Finset (Finset V))
    (hs : ∀ T ∈ C, T.card = 3)
    (hv : ∀ v, (C.filter fun T => v ∈ T).card = 3)
    (hsparse : ∀ A : Finset V, 2 ≤ A.card → A ≠ univ →
      (C.filter fun T => T ⊆ A).card + 2 ≤ A.card) :
    ∃ (h : V ≃ ↥C) (f g : V → V),
      (∀ i, (h i).val = {i, f i, g i}) ∧
      (∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i) ∧
      (∀ v, (univ.filter fun i => f i = v).card + (univ.filter fun i => g i = v).card = 2) ∧
      (∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
        ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r)) := by
  obtain ⟨h,hh⟩ := triple_centers C hs hv
  choose f g hd hr using fun i => split_row i (h i).val (hs _ (h i).property) (hh i)
  exact ⟨h,f,g,hr,hd,two_incoming hv h f g hd hr,survives_deletion hsparse h f g hr⟩

#print axioms unit_orientation
end FractionalCuts
