import MixedSpread

/-!
# No bridge in port graphs

A bridge would separate two shores.
Each shore contains a site away from the bridge and all its neighbors.
Removal of the bridge endpoints would separate two sets of four or more sites.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (site : E × Bool → V)

omit [DecidableEq E] in
/-- No two-color partition of the sites cuts only one rail. -/
theorem mixed_no_bridge
    (hdeg : ∀ v, 4 ≤ (nearSite site v).card)
    (hn : ∀ v, v ∉ nearSite site v)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (nearSite site v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (g : V → Bool) :
    (univ.filter fun i => g (site (i,false)) ≠ g (site (i,true))).card ≠ 1 := by
  intro hcut
  obtain ⟨i, hi⟩ := card_eq_one.mp hcut
  let u : V := site (i, false)
  let v : V := site (i, true)
  have hgi : g u ≠ g v := by
    have hmem : i ∈ {i} := mem_singleton_self i
    rw [← hi, mem_filter] at hmem
    exact hmem.2
  have hcross : ∀ x w, w ∈ nearSite site x → g x ≠ g w →
      (x = u ∧ w = v) ∨ (x = v ∧ w = u) := by
    intro x w hw hxw
    obtain ⟨⟨k, b⟩, hj, rfl⟩ := mem_image.mp hw
    have hjx : site (k, b) = x := (mem_filter.mp hj).2
    have hmem : k ∈ univ.filter fun k => g (site (k, false)) ≠ g (site (k, true)) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases b
      · simpa [nearPort, hjx] using hxw
      · simpa [nearPort, hjx] using hxw.symm
    have hki : k = i := by
      rw [hi, mem_singleton] at hmem
      exact hmem
    subst hki
    cases b
    · exact Or.inl ⟨hjx.symm, rfl⟩
    · exact Or.inr ⟨hjx.symm, rfl⟩
  let A : Finset V := (univ.filter fun x => g x = g u).erase u
  let B : Finset V := (univ.filter fun x => g x = g v).erase v
  have hshore (p : V) : 4 ≤ ((univ.filter fun x => g x = g p).erase p).card := by
    obtain ⟨s,hs,hout⟩ := not_subset.mp (show ¬nearSite site p ⊆ {u,v} from by
      intro h
      have hle : (nearSite site p).card ≤ 2 := (card_le_card h).trans card_le_two
      have := hdeg p
      omega)
    simp only [mem_insert,mem_singleton,not_or] at hout
    have hscolor : g s = g p := by
      apply Classical.byContradiction
      intro h
      rcases hcross p s hs (Ne.symm h) with h1|h1
      · exact hout.2 h1.2
      exact hout.1 h1.2
    have hsub : insert s (nearSite site s) ⊆ univ.filter fun x => g x = g p := by
      intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hw with rfl|hw
      · exact hscolor
      suffices h : g s = g w from h.symm.trans hscolor
      apply Classical.byContradiction
      intro h
      rcases hcross s w hw h with h1|h1
      · exact hout.1 h1.1
      exact hout.2 h1.1
    have hcard := card_le_card hsub
    rw [card_insert_of_not_mem (hn s)] at hcard
    exact le_trans (by have := hdeg s; omega) pred_card_le_card_erase
  have hA4 : 4 ≤ A.card := hshore u
  have hB4 : 4 ≤ B.card := hshore v
  have hAB : Disjoint A B := by
    refine disjoint_left.mpr fun x hxA hxB => hgi ?_
    exact ((mem_filter.mp (mem_erase.mp hxA).2).2).symm.trans
      (mem_filter.mp (mem_erase.mp hxB).2).2
  have hnoLink : ∀ x ∈ A, Disjoint (nearSite site x) B := by
    intro x hxA
    refine disjoint_left.mpr fun w hwn hwB => ?_
    obtain ⟨hxu, hxgu⟩ := mem_erase.mp hxA
    have hgx : g x = g u := (mem_filter.mp hxgu).2
    have hgw : g w = g v := (mem_filter.mp (mem_erase.mp hwB).2).2
    rcases hcross x w hwn (by rw [hgx, hgw]; exact hgi) with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact hxu hx
    · exact hgi (hgx.symm.trans (congrArg g hx))
  have hcomp : (A ∪ B)ᶜ ⊆ {u, v} := by
    intro x hx
    rw [mem_insert, mem_singleton]
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr hxv
      · exfalso
        have hxA : x ∉ A := fun h => mem_compl.mp hx (mem_union_left _ h)
        have hxB : x ∉ B := fun h => mem_compl.mp hx (mem_union_right _ h)
        have h1 : g x ≠ g u := fun h => hxA (mem_erase.mpr ⟨hxu, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
        have h2 : g x ≠ g v := fun h => hxB (mem_erase.mpr ⟨hxv, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
        cases hgx : g x <;> cases hgu : g u <;> cases hgv : g v <;> simp_all
  have hge := hsep A B hAB hnoLink hA4 hB4
  have hle : (A ∪ B)ᶜ.card ≤ 2 := (card_le_card hcomp).trans card_le_two
  omega

#print axioms mixed_no_bridge

end CyclePorts
