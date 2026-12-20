import LinkPrice
import LinkChildren
import LinkCarries
import LinkRegular
import SideEdges

/-!
# Induction on the size of a regular shore

In a regular shore a two-edge cut gives two smaller regular shores.
One flexible response suffices for the first inequality.
The two ordinary responses give the second inequality.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

/-- The two price inequalities on regular shores with minimum internal cut three. -/
def UnsplitRules (n : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (g : E → V × V) (a : Port → V),
    Fintype.card V < n → Function.Injective a → RegularShore g (a ∘ numberPorts) →
    (∀ z, PathSubtour.Nonconstant z → 3 ≤ boundary g z) →
    FourPort g a univ ∧ Flexible g a univ

/-- The two inequalities persist through each cut with two internal edges. -/
theorem regular_rules {n : ℕ} (hb : UnsplitRules n)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Port → V} (hg : RegularShore g (a ∘ numberPorts))
    (hn : Fintype.card V < n) :
    FourPort g a univ ∧ Flexible g a univ := by
  by_cases hmin : ∀ z, PathSubtour.Nonconstant z → 3 ≤ boundary g z
  · cases subsingleton_or_nontrivial V with
    | inl h => exact singleton_rules hg
    | inr h => exact hb g a hn (distinct_ends hg hmin) hg hmin
  push_neg at hmin
  obtain ⟨z, hz, hd⟩ := hmin
  obtain ⟨hk, hp⟩ := two_links hg z hz (by omega)
  obtain ⟨d⟩ := enumerate_edges (g := g) (z := z) (D := Bool) (by simpa using hk)
  obtain ⟨p⟩ := enumerate_ports (a := a) (z := z) hp
  obtain ⟨u, ul, ur⟩ := vertex_order z
  obtain ⟨π, hπ⟩ := port_order d p u ul ur
  obtain ⟨v, hv⟩ := edge_order d p u ul ur
  have hnew := hv.symm.regular (π := π.symm) (a := a)
    (b := rim (childPort d p false) (childPort d p true)) (fun j => by
      rw [← u.apply_eq_iff_eq, u.apply_symm_apply, hπ, π.apply_symm_apply]) hg
  obtain ⟨hl, hr⟩ := regular_children hnew
  obtain ⟨hf, hj⟩ := regular_rules hb hl ((smaller_side hz false).trans hn)
  obtain ⟨hf', _⟩ := regular_rules hb hr ((smaller_side hz true).trans hn)
  apply hv.rules hπ
  · simpa using link_four_port hj hf'
  · simpa using link_flexible hf hf'
termination_by Fintype.card V
decreasing_by
  · exact smaller_side hz false
  · exact smaller_side hz true

#print axioms regular_rules

end RailBridge.TwoPort
