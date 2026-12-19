import MixedSpread

/-!
# No bridge in port graphs

A bridge divides the sites into two shores.
Each site in a shore has two or more neighbors in that shore.
Thus each shore has six or more sites.
Each shore retains five or more sites after removal of its bridge endpoint.
No rail connects these two sets, and only two sites stay outside them.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (site : E × Bool → V)

omit [DecidableEq E] in
/-- No two-color partition of the sites cuts only one rail. -/
theorem mixed_no_bridge
    (hdeg : ∀ v, 3 ≤ (nearSite site v).card)
    (hn : ∀ v, v ∉ nearSite site v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ nearSite site v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (nearSite site v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (g : V → Bool) :
    (univ.filter fun i => g (site (i,false)) ≠ g (site (i,true))).card ≠ 1 := by
  have _ := hn
  intro hcut
  obtain ⟨i, hi⟩ := card_eq_one.mp hcut
  let e (b : Bool) : V := site (i, b)
  have hgi : g (e false) ≠ g (e true) := by
    have h := hi.symm ▸ mem_singleton_self i
    exact (mem_filter.mp h).2
  have hge (b : Bool) : g (e b) ≠ g (e !b) := Bool.casesOn b hgi hgi.symm
  have hcross (b : Bool) {x w : V} (hw : w ∈ nearSite site x)
      (hx : g x = g (e b)) (hw' : g w ≠ g (e b)) : x = e b ∧ w = e !b := by
    obtain ⟨⟨k, c⟩, hj, rfl⟩ := mem_image.mp hw
    have hjx : site (k, c) = x := (mem_filter.mp hj).2
    have hxw : g x ≠ g (nearPort site (k, c)) := hx ▸ hw'.symm
    have hki : k = i := mem_singleton.mp <| hi ▸ mem_filter.mpr ⟨mem_univ _, by
      cases c <;> [simpa [nearPort, hjx] using hxw; simpa [nearPort, hjx] using hxw.symm]⟩
    subst hki
    have hcb : c = b := by
      cases b <;> cases c <;>
        first | rfl | exact absurd (hx.symm.trans (by rw [← hjx]; rfl)) (hge _)
    subst hcb
    exact ⟨hjx.symm, rfl⟩
  let S (b : Bool) : Finset V := univ.filter fun x => g x = g (e b)
  let A (b : Bool) : Finset V := (S b).erase (e b)
  have hshore (b : Bool) : 4 ≤ (A b).card := by
    have hS6 : 6 ≤ (S b).card := by
      by_cases h6 : 6 ≤ (S b).card
      · exact h6
      · obtain ⟨x, hx, hd⟩ := hg (S b) ⟨e b, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ (by omega)
        have hsub : nearSite site x ⊆ insert (e !b) (S b ∩ nearSite site x) := fun w hw => by
          by_cases hwg : g w = g (e b)
          · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwg⟩, hw⟩)
          · exact mem_insert.mpr (Or.inl (hcross b hw (mem_filter.mp hx).2 hwg).2)
        have := (hdeg x).trans ((card_le_card hsub).trans (card_insert_le _ _))
        omega
    exact le_trans (by omega) pred_card_le_card_erase
  have hAB : Disjoint (A false) (A true) := disjoint_left.mpr fun _ hx0 hx1 =>
    hgi <| ((mem_filter.mp (mem_erase.mp hx0).2).2).symm.trans
      (mem_filter.mp (mem_erase.mp hx1).2).2
  have hnoLink : ∀ x ∈ A false, Disjoint (nearSite site x) (A true) := fun _ hx =>
    disjoint_left.mpr fun _ hwn hw =>
      let ⟨hxe, hxg⟩ := mem_erase.mp hx
      hxe (hcross false hwn (mem_filter.mp hxg).2
        ((mem_filter.mp (mem_erase.mp hw).2).2 ▸ hgi.symm)).1
  have hcomp : (A false ∪ A true)ᶜ ⊆ {e false, e true} := fun x hx => by
    have hxA (b : Bool) (hxg : g x = g (e b)) : x = e b := by
      by_cases hxe : x = e b
      · exact hxe
      · have hm : x ∈ A b := mem_erase.mpr ⟨hxe, mem_filter.mpr ⟨mem_univ _, hxg⟩⟩
        exact absurd (by cases b; exact mem_union_left _ hm; exact mem_union_right _ hm)
          (mem_compl.mp hx)
    rw [mem_insert, mem_singleton]
    cases hgx : g x <;> cases hg0 : g (e false) <;> cases hg1 : g (e true)
    all_goals first
      | exact Or.inl (hxA false (hgx.trans hg0.symm))
      | exact Or.inr (hxA true (hgx.trans hg1.symm))
      | exact absurd (hg0.trans hg1.symm) hgi
  have hge_sep := hsep (A false) (A true) hAB hnoLink (hshore false) (hshore true)
  have hle : (A false ∪ A true)ᶜ.card ≤ 2 := (card_le_card hcomp).trans card_le_two
  omega

#print axioms mixed_no_bridge

end CyclePorts
