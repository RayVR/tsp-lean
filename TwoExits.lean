import BridgeExchange
import Mathlib.Data.Finset.Max

/-!
# Add one arc to a tree and keep the other arcs connected

Each vertex has two outgoing arcs. The reached set R contains the root.
A candidate arc starts outside R and ends in R. A set with that arc
as its only free exit prevents its use.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (a : V × Bool → V)

/-- After the removal of one arc, each nonempty proper set still has an exit. -/
def TwoExits : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ univ → ∀ e : V × Bool,
    ∃ f : V × Bool, f.1 ∈ S ∧ a f ∉ S ∧ f ≠ e

variable {r : V} {R : Finset V} {free : V × Bool → Prop}
    (hr : r ∈ R) (h2 : TwoExits a)
    (hu : ∀ e : V × Bool, e.1 ∉ R → free e)
    (hf : ∀ S : Finset V, S.Nonempty → r ∉ S →
      ∃ e : V × Bool, e.1 ∈ S ∧ a e ∉ S ∧ free e)

include hr h2 hu hf in
theorem reserve_exit (hR : R ≠ univ) :
    ∃ e : V × Bool, e.1 ∉ R ∧ a e ∈ R ∧
      ∀ S : Finset V, S.Nonempty → r ∉ S →
        ∃ f : V × Bool, f.1 ∈ S ∧ a f ∉ S ∧ free f ∧ f ≠ e := by
  classical
  let blocks := fun (e : V × Bool) (S : Finset V) =>
    S.Nonempty ∧ r ∉ S ∧ ∀ f : V × Bool, f.1 ∈ S → a f ∉ S → free f → f = e
  by_contra h
  have fail (e : V × Bool) (he : e.1 ∉ R) (ha : a e ∈ R) : ∃ S, blocks e S := by
    by_contra! hb
    apply h
    refine ⟨e, he, ha, ?_⟩
    intro S hs hr'
    by_contra hn
    exact hb S ⟨hs,hr', fun f h₁ h₂ h₃ => by_contra fun hne => hn ⟨f,h₁,h₂,h₃,hne⟩⟩
  have unique {e : V × Bool} {S} (hs : blocks e S) : e.1 ∈ S ∧ a e ∉ S := by
    obtain ⟨f,hf₁,hf₂,hf₃⟩ := hf S hs.1 hs.2.1
    rw [← hs.2.2 f hf₁ hf₂ hf₃]
    exact ⟨hf₁,hf₂⟩
  let B := univ.filter fun S => ∃ e : V × Bool, e.1 ∉ R ∧ a e ∈ R ∧ blocks e S
  have hB : B.Nonempty := by
    have hne : Rᶜ.Nonempty := nonempty_iff_ne_empty.mpr (mt (compl_eq_empty_iff R).mp hR)
    obtain ⟨e,he,ha,_⟩ := hf _ hne (by simpa using hr)
    have he' := mem_compl.mp he
    have ha' : a e ∈ R := by simpa using ha
    obtain ⟨S,hs⟩ := fail e he' ha'
    exact ⟨S, mem_filter.mpr ⟨mem_univ _, e, he', ha', hs⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image B card hB
  obtain ⟨e,he,ha,hs⟩ := (mem_filter.mp hS).2
  obtain ⟨hes,hnes⟩ := unique hs
  have hpr : S \ R ≠ univ := by
    intro hu'
    exact (mem_sdiff.mp (hu' ▸ mem_univ r : r ∈ S \ R)).2 hr
  obtain ⟨f, hf₁, hf₂, hne⟩ := h2 (S \ R) ⟨e.1,mem_sdiff.mpr ⟨hes,he⟩⟩ hpr e
  obtain ⟨hfs,hfr⟩ := mem_sdiff.mp hf₁
  have hfas : a f ∈ S := by_contra fun h' => hne (hs.2.2 f hfs h' (hu f hfr))
  have hfar : a f ∈ R := by_contra fun h' => hf₂ (mem_sdiff.mpr ⟨hfas,h'⟩)
  obtain ⟨T,ht⟩ := fail f hfr hfar
  obtain ⟨hft,hfat⟩ := unique ht
  have heT : e.1 ∉ T := by
    intro heT
    have hae : a e ∈ T := by_contra fun h' => hne (ht.2.2 e heT h' (hu e he)).symm
    obtain ⟨g,hg,hg',hg''⟩ := hf (S ∪ T)
      ⟨f.1,mem_union_left _ hfs⟩ (by simp [hs.2.1,ht.2.1])
    rcases mem_union.mp hg with h|h
    · rw [hs.2.2 g h (fun k => hg' (mem_union_left _ k)) hg''] at hg'
      exact hg' (mem_union_right _ hae)
    · rw [ht.2.2 g h (fun k => hg' (mem_union_right _ k)) hg''] at hg'
      exact hg' (mem_union_left _ hfas)
  have hb : blocks f (S ∩ T) := by
    refine ⟨⟨f.1,mem_inter.mpr ⟨hfs,hft⟩⟩, fun h => hs.2.1 (mem_inter.mp h).1,?_⟩
    intro g hg hg' hg''
    have hgs : a g ∈ S := by
      by_contra h
      have eq := hs.2.2 g (mem_inter.mp hg).1 h hg''
      exact heT (eq ▸ (mem_inter.mp hg).2)
    exact ht.2.2 g (mem_inter.mp hg).2 (fun h => hg' (mem_inter.mpr ⟨hgs,h⟩)) hg''
  have hlt : S ∩ T ⊂ S := by
    refine ⟨inter_subset_left, ?_⟩
    exact fun h => heT (mem_inter.mp (h hes)).2
  exact not_le_of_gt (card_lt_card hlt)
    (hmin _ (mem_filter.mpr ⟨mem_univ _, f, hfr, hfar, hb⟩))

#print axioms reserve_exit

end
end RailBridge
