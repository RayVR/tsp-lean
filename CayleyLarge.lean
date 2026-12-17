import ThetaFrame
import CayleyCut

/-!
Cut lower bound for a Cayley graph without the identity.

This file proves a lower bound for a finite group `G` without the identity.
Each nonidentity vertex keeps the generator step when the product is not `1`.
When `4 * B + 8 ≤ D`, each nonempty proper subset has a minimum of `2 * B + 4` boundary edges.
-/

namespace CayleyLarge

open Finset

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {D B : ℕ}

local notation "H" => {v : G // v ≠ (1 : G)}

/-- The map `σ` sends the boundary of `A` to the boundary of `Aᶜ`. -/
private theorem outside_compl (σ : H × Fin D → H × Fin D) (hinvσ : Function.Involutive σ)
    (A : Finset H) :
    ThetaFrame.outside σ Aᶜ = (ThetaFrame.outside σ A).image σ := by
  ext x
  simp only [ThetaFrame.outside, mem_filter, mem_product, mem_univ, and_true, mem_compl,
    not_not, mem_image]
  constructor
  · intro hx
    refine ⟨σ x, ⟨hx.2, ?_⟩, hinvσ x⟩
    simpa [hinvσ x] using hx.1
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨hy2, ?_⟩
    simpa [hinvσ y] using hy1

omit [Fintype G] in
/-- Boundary edges away from `1` map into `ThetaFrame.outside`. -/
private theorem card_boundary_ne_one_le_outside
    (g : Fin D → G)
    (σ : H × Fin D → H × Fin D)
    (hnormal : ∀ x : H × Fin D, x.1.val * g x.2 ≠ 1 →
      (σ x).1.val = x.1.val * g x.2 ∧ (σ x).2 = x.2)
    (A : Finset H) :
    ((CayleyCut.boundary g (A.image Subtype.val)).filter
      (fun z : G × Fin D => z.1 * g z.2 ≠ 1)).card ≤
      (ThetaFrame.outside σ A).card := by
  let lift : H × Fin D → G × Fin D := fun x => (x.1.val, x.2)
  have hsub :
      (CayleyCut.boundary g (A.image Subtype.val)).filter
        (fun z : G × Fin D => z.1 * g z.2 ≠ 1) ⊆
      (ThetaFrame.outside σ A).image lift := by
    intro z hz
    simp only [CayleyCut.boundary, mem_filter, mem_product, mem_univ, and_true] at hz
    rcases hz with ⟨⟨hzA, hznot⟩, hne1⟩
    rcases mem_image.mp hzA with ⟨v, hvA, hvz⟩
    refine mem_image.mpr ⟨(v, z.2), ?_, Prod.ext hvz rfl⟩
    simp only [ThetaFrame.outside, mem_filter, mem_product, mem_univ, and_true]
    refine ⟨hvA, ?_⟩
    intro hmem
    have hvne : v.val * g z.2 ≠ 1 := by simpa [hvz] using hne1
    have hstep := (hnormal (v, z.2) hvne).1
    apply hznot
    exact mem_image.mpr ⟨(σ (v, z.2)).1, hmem, by simpa [hvz] using hstep⟩
  exact (card_le_card hsub).trans card_image_le

/-- Each nonempty proper subset of `H` has a minimum of `2 * B + 4` boundary edges. -/
theorem large
    (g : Fin D → G)
    (hinv : ∀ i, g i * g i = 1)
    (hne : ∀ i, g i ≠ 1)
    (hinj : Function.Injective g)
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    (σ : H × Fin D → H × Fin D)
    (hinvσ : Function.Involutive σ)
    (hnormal : ∀ x : H × Fin D, x.1.val * g x.2 ≠ 1 →
      (σ x).1.val = x.1.val * g x.2 ∧ (σ x).2 = x.2)
    (hD : 4 * B + 8 ≤ D) :
    ∀ A : Finset H, A.Nonempty → A ≠ univ → 2 * B + 4 ≤ (ThetaFrame.outside σ A).card := by
  intro A hA hAu
  let AG : Finset G := A.image Subtype.val
  let AcG : Finset G := Aᶜ.image Subtype.val
  have hAc_ne : Aᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hAu
    ext x
    have hx : x ∉ Aᶜ := by simp [h]
    simpa using hx
  have hAG_ne : AG.Nonempty := hA.image _
  have hAcG_ne : AcG.Nonempty := hAc_ne.image _
  have hAG_univ : AG ≠ univ := by
    intro hEq
    have h1 : (1 : G) ∈ AG := by simp [hEq]
    rcases mem_image.mp h1 with ⟨v, _, hv⟩
    exact v.2 hv
  have hAcG_univ : AcG ≠ univ := by
    intro hEq
    have h1 : (1 : G) ∈ AcG := by simp [hEq]
    rcases mem_image.mp h1 with ⟨v, _, hv⟩
    exact v.2 hv
  have hbdA : D ≤ (CayleyCut.boundary g AG).card :=
    CayleyCut.degree_le_boundary g hinv hne hinj hgen AG hAG_ne hAG_univ
  have hbdAc : D ≤ (CayleyCut.boundary g AcG).card :=
    CayleyCut.degree_le_boundary g hinv hne hinj hgen AcG hAcG_ne hAcG_univ
  let toOneA := (CayleyCut.boundary g AG).filter (fun z : G × Fin D => z.1 * g z.2 = 1)
  let awayA := (CayleyCut.boundary g AG).filter (fun z : G × Fin D => z.1 * g z.2 ≠ 1)
  let toOneAc := (CayleyCut.boundary g AcG).filter (fun z : G × Fin D => z.1 * g z.2 = 1)
  let awayAc := (CayleyCut.boundary g AcG).filter (fun z : G × Fin D => z.1 * g z.2 ≠ 1)
  have hsplitA : toOneA.card + awayA.card = (CayleyCut.boundary g AG).card := by
    simpa [toOneA, awayA] using
      filter_card_add_filter_neg_card_eq_card
        (s := CayleyCut.boundary g AG) (p := fun z : G × Fin D => z.1 * g z.2 = 1)
  have hsplitAc : toOneAc.card + awayAc.card = (CayleyCut.boundary g AcG).card := by
    simpa [toOneAc, awayAc] using
      filter_card_add_filter_neg_card_eq_card
        (s := CayleyCut.boundary g AcG) (p := fun z : G × Fin D => z.1 * g z.2 = 1)
  have hdisjG : Disjoint AG AcG := by
    rw [disjoint_left]
    intro u huA huAc
    rcases mem_image.mp huA with ⟨v, hvA, rfl⟩
    rcases mem_image.mp huAc with ⟨w, hwAc, hwv⟩
    have hvw : w = v := Subtype.ext hwv
    rw [hvw] at hwAc
    exact (mem_compl.mp hwAc) hvA
  have hdisj_toOne : Disjoint toOneA toOneAc := by
    rw [disjoint_left]
    intro z hzA hzAc
    have hz1A : z.1 ∈ AG := (mem_product.mp (mem_filter.mp (mem_filter.mp hzA).1).1).1
    have hz1Ac : z.1 ∈ AcG := (mem_product.mp (mem_filter.mp (mem_filter.mp hzAc).1).1).1
    exact disjoint_left.mp hdisjG hz1A hz1Ac
  have hsub_toOne :
      toOneA ∪ toOneAc ⊆ (univ : Finset (Fin D)).image (fun i : Fin D => (g i, i)) := by
    intro z hz
    have hmul : z.1 * g z.2 = 1 := by
      rcases mem_union.mp hz with hzA | hzAc
      · exact (mem_filter.mp hzA).2
      · exact (mem_filter.mp hzAc).2
    have hgz : g z.2 = z.1 := by
      calc
        g z.2 = 1 * g z.2 := (one_mul _).symm
        _ = (z.1 * g z.2) * g z.2 := by rw [hmul]
        _ = z.1 * (g z.2 * g z.2) := mul_assoc _ _ _
        _ = z.1 * 1 := by rw [hinv z.2]
        _ = z.1 := mul_one _
    exact mem_image.mpr ⟨z.2, mem_univ _, Prod.ext hgz rfl⟩
  have htoOne_le : toOneA.card + toOneAc.card ≤ D := by
    rw [← card_union_of_disjoint hdisj_toOne]
    calc
      (toOneA ∪ toOneAc).card
        ≤ ((univ : Finset (Fin D)).image (fun i : Fin D => (g i, i))).card :=
          card_le_card hsub_toOne
      _ ≤ (univ : Finset (Fin D)).card := card_image_le
      _ = D := by simp
  have hawayA_le : awayA.card ≤ (ThetaFrame.outside σ A).card :=
    card_boundary_ne_one_le_outside g σ hnormal A
  have hawayAc_le : awayAc.card ≤ (ThetaFrame.outside σ Aᶜ).card :=
    card_boundary_ne_one_le_outside g σ hnormal Aᶜ
  have hout_compl : (ThetaFrame.outside σ Aᶜ).card = (ThetaFrame.outside σ A).card := by
    rw [outside_compl σ hinvσ A]
    exact card_image_of_injective _ hinvσ.injective
  omega

end CayleyLarge

#print axioms CayleyLarge.large
