import ThetaFrame
import CayleyVertex

/-!
Majority color bound for a Cayley graph without the identity.

This file proves a majority bound for a Boolean function on nonidentity ports.
Each nonidentity vertex keeps the generator step when the product is not `1`.
When `4 * B + 8 ≤ D`, a color `b` gives the majority.
A maximum of `B` vertices have a port of a different color.
-/

namespace CayleyColors

open Finset

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {D B : ℕ}

local notation "H" => {v : G // v ≠ (1 : G)}

/-- For one color `b`, a maximum of `B` vertices have a port of a different color. -/
theorem majority
    (g : Fin D → G)
    (hinv : ∀ i, g i * g i = 1)
    (hne : ∀ i, g i ≠ 1)
    (hinj : Function.Injective g)
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    (σ : H × Fin D → H × Fin D)
    (hnormal : ∀ x : H × Fin D, x.1.val * g x.2 ≠ 1 →
      (σ x).1.val = x.1.val * g x.2 ∧ (σ x).2 = x.2)
    (hD : 4 * B + 8 ≤ D)
    (f : H × Fin D → Bool)
    (hc : (ThetaFrame.changes σ f).card < 4)
    (hm : (Finset.univ.filter (fun v : H => ∃ i j : Fin D, f (v, i) ≠ f (v, j))).card + 3 ≤ B) :
    ∃ b, ((Finset.univ.filter fun x => f x ≠ b).image Prod.fst).card ≤ B := by
  let mixed : Finset H :=
    Finset.univ.filter (fun v : H => ∃ i j : Fin D, f (v, i) ≠ f (v, j))
  have hm' : mixed.card + 3 ≤ B := hm
  let A : Finset H := Finset.univ.filter (fun v : H => ∀ i : Fin D, f (v, i) = true)
  by_cases hA : A.Nonempty
  · let AG : Finset G := A.image Subtype.val
    let mixedG : Finset G := mixed.image Subtype.val
    let changeTargetG : Finset G :=
      (ThetaFrame.changes σ f).image (fun x => (σ x).1.val)
    have hbd_sub : CayleyVertex.nbr g AG \ AG ⊆ insert (1 : G) (mixedG ∪ changeTargetG) := by
      intro y hy
      rcases mem_sdiff.mp hy with ⟨hy_nbr, hy_not_AG⟩
      rcases (CayleyVertex.mem_nbr g AG).mp hy_nbr with hy_AG | ⟨u, hu_AG, i, rfl⟩
      · exact False.elim (hy_not_AG hy_AG)
      · rcases mem_image.mp hu_AG with ⟨v, hvA, rfl⟩
        by_cases h1 : v.val * g i = 1
        · exact mem_insert.mpr (Or.inl h1)
        · refine mem_insert.mpr (Or.inr ?_)
          let w : H := ⟨v.val * g i, h1⟩
          have hw_not_A : w ∉ A := by
            intro hwA
            exact hy_not_AG (mem_image.mpr ⟨w, hwA, rfl⟩)
          have hw_exists : ∃ j : Fin D, f (w, j) ≠ true := by
            have hnot : ¬ ∀ j : Fin D, f (w, j) = true := by
              simpa [A] using hw_not_A
            exact Classical.not_forall.mp hnot
          by_cases hwm : w ∈ mixed
          · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨w, hwm, rfl⟩))
          · refine mem_union.mpr (Or.inr ?_)
            rcases hw_exists with ⟨j, hwj⟩
            have hwi_eq_hwj : f (w, i) = f (w, j) := by
              by_contra hne_f
              exact hwm (mem_filter.mpr ⟨mem_univ w, ⟨i, j, hne_f⟩⟩)
            have hσ := hnormal (v, i) h1
            have hσ_eq : σ (v, i) = (w, i) := Prod.ext (Subtype.ext hσ.1) hσ.2
            have hvi : f (v, i) = true := (mem_filter.mp hvA).2 i
            have hchange : (v, i) ∈ ThetaFrame.changes σ f := by
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              rw [hσ_eq, hvi, hwi_eq_hwj]
              exact Ne.symm hwj
            exact mem_image.mpr ⟨(v, i), hchange, hσ.1⟩
    have hbad_card : (mixedG ∪ changeTargetG).card ≤ B := by
      have h1 : (mixedG ∪ changeTargetG).card ≤ mixedG.card + changeTargetG.card :=
        card_union_le mixedG changeTargetG
      have h2 : mixedG.card ≤ mixed.card := card_image_le
      have h3 : changeTargetG.card ≤ (ThetaFrame.changes σ f).card := card_image_le
      omega
    have hbd_card : (CayleyVertex.nbr g AG).card - AG.card ≤ B + 1 := by
      have hsdiff : (CayleyVertex.nbr g AG \ AG).card = (CayleyVertex.nbr g AG).card - AG.card :=
        card_sdiff (CayleyVertex.subset_nbr g AG)
      have hle : (CayleyVertex.nbr g AG \ AG).card ≤ (insert (1 : G) (mixedG ∪ changeTargetG)).card :=
        card_le_card hbd_sub
      have hins : (insert (1 : G) (mixedG ∪ changeTargetG)).card ≤ (mixedG ∪ changeTargetG).card + 1 :=
        card_insert_le _ _
      omega
    have hnbr_univ : CayleyVertex.nbr g AG = Finset.univ := by
      by_contra hnu
      have hAG_ne : AG.Nonempty := hA.image Subtype.val
      have hvb := CayleyVertex.vertex_bound g hinv hne hinj hgen AG hAG_ne hnu
      omega
    refine ⟨true, ?_⟩
    let dev : Finset H := (Finset.univ.filter fun x => f x ≠ true).image Prod.fst
    have hdev_sub : dev.image Subtype.val ⊆ mixedG ∪ changeTargetG := by
      intro y hy
      rcases mem_image.mp hy with ⟨w, hw_dev, rfl⟩
      rcases mem_image.mp hw_dev with ⟨⟨w', j⟩, hmem, hw_eq⟩
      simp only at hw_eq
      subst hw_eq
      have hwj : f (w', j) ≠ true := (mem_filter.mp hmem).2
      have hw_not_AG : w'.val ∉ AG := by
        intro hw_AG
        rcases mem_image.mp hw_AG with ⟨v, hvA, hv_eq⟩
        have hv_w : v = w' := Subtype.ext hv_eq
        subst hv_w
        exact hwj ((mem_filter.mp hvA).2 j)
      have hw_sdiff : w'.val ∈ CayleyVertex.nbr g AG \ AG :=
        mem_sdiff.mpr ⟨by simp [hnbr_univ], hw_not_AG⟩
      rcases mem_insert.mp (hbd_sub hw_sdiff) with h1 | hgood
      · exact False.elim (w'.2 h1)
      · exact hgood
    have hdev_card : dev.card = (dev.image Subtype.val).card :=
      (card_image_of_injective dev Subtype.val_injective).symm
    exact hdev_card.le.trans ((card_le_card hdev_sub).trans hbad_card)
  · refine ⟨false, ?_⟩
    have hdev_sub : ((Finset.univ.filter fun x => f x ≠ false).image Prod.fst) ⊆ mixed := by
      intro v hv
      rcases mem_image.mp hv with ⟨⟨v', i⟩, hmem, hv_eq⟩
      simp only at hv_eq
      subst hv_eq
      have hvi : f (v', i) ≠ false := (mem_filter.mp hmem).2
      have hvi_true : f (v', i) = true := by
        cases hval : f (v', i)
        · exact False.elim (hvi hval)
        · rfl
      have hv_not_A : v' ∉ A := fun hvA => hA ⟨v', hvA⟩
      have hnot : ¬ ∀ j : Fin D, f (v', j) = true := by
        simpa [A] using hv_not_A
      rcases Classical.not_forall.mp hnot with ⟨j, hvj⟩
      refine mem_filter.mpr ⟨mem_univ v', ⟨i, j, ?_⟩⟩
      rw [hvi_true]
      exact Ne.symm hvj
    have hle : ((Finset.univ.filter fun x => f x ≠ false).image Prod.fst).card ≤ mixed.card :=
      card_le_card hdev_sub
    omega

end CayleyColors

#print axioms CayleyColors.majority
