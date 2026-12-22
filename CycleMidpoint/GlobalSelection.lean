import CycleMidpoint.CompleteSelection
import CycleMidpoint.StableTransfer

namespace CycleMidpoint
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop}

/-- Select a stable even vertex or a stable adjacent odd pair. -/
theorem exists_stable_even_or_pair
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hconnected : ConnectedAway g ∅)
    (P : Finset V) (hPcard : P.card ≤ 2) (hPclique : Clique g P)
    (hunprotected : ∃ v, v ∉ P)
    (hneighbors : ∀ v ∉ P, ∃ a b c,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g v a ∧ g v b ∧ g v c)
    (EvenNode : V → Prop) :
    (∃ a, a ∉ P ∧ EvenNode a ∧ Stable g a) ∨
    (∃ a b, a ∉ P ∧ b ∉ P ∧ ¬EvenNode a ∧ ¬EvenNode b ∧
      g a b ∧ Stable g a ∧ Stable g b ∧ StablePair g a b) := by
  classical
  obtain ⟨T, S, hST, hScard, hnonempty, hprotected, hretain,
      hfour, hthree, hext⟩ :=
    exists_protected_leaf_torso hsymm hirr hconnected P hPcard hPclique
      hunprotected hneighbors
  let includeS : ↑S ↪ ↑T :=
    ⟨fun s ↦ ⟨s.1, hST s.property⟩, fun x y h ↦ Subtype.val_injective
      (congrArg (fun z : ↑T ↦ z.1) h)⟩
  let B : Finset ↑T := univ.map includeS
  have hBmem (w : ↑T) : w ∈ B ↔ w.1 ∈ S := by
    constructor
    · intro hw
      obtain ⟨s, -, hs⟩ := mem_map.mp hw
      exact hs ▸ s.property
    · intro hw
      let s : ↑S := ⟨w.1, hw⟩
      have hs : includeS s = w := Subtype.ext rfl
      exact mem_map.mpr ⟨s, mem_univ s, hs⟩
  have hBcard : B.card ≤ 2 := by
    rw [show B.card = S.card by simp [B, includeS]]
    exact hScard
  have hBclique : Clique (leafTorso g T S) B := by
    intro x hx y hy hxy
    exact Or.inr ⟨(hBmem x).mp hx, (hBmem y).mp hy, hxy⟩
  have htorso_neighbors : ∀ w ∉ B, ∃ a b c,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      leafTorso g T S w a ∧ leafTorso g T S w b ∧ leafTorso g T S w c := by
    intro w hwB
    have hwS : w.1 ∉ S := fun h ↦ hwB ((hBmem w).mpr h)
    have hwP : w.1 ∉ P := by
      intro hwP
      exact hwS (hprotected hwP w.property)
    obtain ⟨a, b, c, hab, hac, hbc, hwa, hwb, hwc⟩ := hneighbors w.1 hwP
    have haT := hretain w.property hwS hwa
    have hbT := hretain w.property hwS hwb
    have hcT := hretain w.property hwS hwc
    exact ⟨⟨a, haT⟩, ⟨b, hbT⟩, ⟨c, hcT⟩,
      fun h ↦ hab (congrArg Subtype.val h),
      fun h ↦ hac (congrArg Subtype.val h),
      fun h ↦ hbc (congrArg Subtype.val h), Or.inl hwa, Or.inl hwb, Or.inl hwc⟩
  have hretain' : ∀ {v : V}, v ∈ T → v ∉ S → ∀ {w : V}, g v w → w ∈ T := by
    intro v hvT hvS w hvw
    exact hretain hvT hvS hvw
  have hpick := select_even_or_robust_pair_complete
    (leafTorso_symmetric hsymm) (leafTorso_irreflexive hirr)
    (by simpa using hfour) hthree B hBcard hBclique
    (fun w : ↑T ↦ EvenNode w.1) htorso_neighbors
  rcases hpick with ⟨a, haB, haeven⟩ |
      ⟨a, b, haB, hbB, haodd, hbodd, habTorso, hrobust⟩
  · have haS : a.1 ∉ S := fun h ↦ haB ((hBmem a).mpr h)
    have haP : a.1 ∉ P := by
      intro h
      exact haS (hprotected h a.property)
    exact Or.inl ⟨a.1, haP, haeven,
      @stable_of_leaf_torso V _ g T S hsymm hirr hST hScard hretain' hfour
        hthree hext a.1 a.property haS⟩
  · have haS : a.1 ∉ S := fun h ↦ haB ((hBmem a).mpr h)
    have hbS : b.1 ∉ S := fun h ↦ hbB ((hBmem b).mpr h)
    have haP : a.1 ∉ P := by
      intro h
      exact haS (hprotected h a.property)
    have hbP : b.1 ∉ P := by
      intro h
      exact hbS (hprotected h b.property)
    have hab : g a.1 b.1 := by
      rcases habTorso with hab | ⟨ha, -, -⟩
      · exact hab
      · exact (haS ha).elim
    have hna := hneighbors a.1 haP
    have hnb := hneighbors b.1 hbP
    refine Or.inr ⟨a.1, b.1, haP, hbP, haodd, hbodd, hab, ?_, ?_, ?_⟩
    · exact @stable_of_leaf_torso V _ g T S hsymm hirr hST hScard hretain'
        hfour hthree hext a.1 a.property haS
    · exact @stable_of_leaf_torso V _ g T S hsymm hirr hST hScard hretain'
        hfour hthree hext b.1 b.property hbS
    · exact @stablePair_of_leaf_torso V _ g T S hsymm hirr hST hScard
        hretain' hfour hthree hext a.1 b.1 a.property b.property haS hbS hab
        hrobust hna hnb

end CycleMidpoint
