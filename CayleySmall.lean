import ThetaFrame
import GirthCount

/-!
Small sets of group elements different from `1` obey two incidence bounds for a Cayley involution.
The proof uses `GirthCount.incidence_le` on the image of `A` and on `insert 1` of that image.
-/

namespace CayleySmall

open Finset

/-- Each generator is different from `1` when the girth bound is `1` or more. -/
private lemma generator_ne_one {G : Type} [Group G] {D R : ℕ}
    (g : Fin D → G)
    (hfree : ∀ l : List (Fin D), l.Chain' (· ≠ ·) → l ≠ [] → l.length ≤ R →
      (l.map g).prod ≠ (1 : G))
    (hR : 1 ≤ R) (i : Fin D) : g i ≠ 1 := by
  intro hgi
  exact hfree [i] (List.chain'_singleton i) (List.cons_ne_nil i [])
    (by simp [hR]) (by simp [hgi])

/-- Small nonempty subsets obey the two incidence bounds of `ThetaFrame.Wide`. -/
theorem small {G : Type} [Group G] [DecidableEq G] {D B R : ℕ}
    (g : Fin D → G)
    (hinv : ∀ i, g i * g i = 1)
    (hfree : ∀ l : List (Fin D), l.Chain' (· ≠ ·) → l ≠ [] → l.length ≤ R →
      (l.map g).prod ≠ (1 : G))
    (hR : B + 1 ≤ R)
    (σ : {v : G // v ≠ 1} × Fin D → {v : G // v ≠ 1} × Fin D)
    (hinvσ : Function.Involutive σ)
    (hnormal : ∀ x : {v : G // v ≠ 1} × Fin D,
      x.1.val * g x.2 ≠ 1 → (σ x).1.val = x.1.val * g x.2 ∧ (σ x).2 = x.2)
    (hspecial : ∀ x : {v : G // v ≠ 1} × Fin D,
      x.1.val * g x.2 = 1 → (σ x).1.val * g (σ x).2 = 1) :
    ∀ A : Finset {v : G // v ≠ 1}, A.Nonempty → A.card ≤ B →
      (ThetaFrame.inside σ A).card + 2 ≤ 2 * A.card ∧
      (ThetaFrame.inside σ A).card + 2 * (ThetaFrame.tips σ A).card ≤ 2 * A.card := by
  intro A hA hAB
  have hne : ∀ i : Fin D, g i ≠ 1 := generator_ne_one g hfree (by omega)
  let S : Finset G := A.image Subtype.val
  have hScard : S.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
  have hSne : S.Nonempty := hA.image Subtype.val
  have h1notS : (1 : G) ∉ S := by
    intro h1
    rcases Finset.mem_image.mp h1 with ⟨v, _, hv⟩
    exact v.property hv
  let S1 : Finset G := insert 1 S
  have hS1card : S1.card = A.card + 1 := by
    rw [Finset.card_insert_of_not_mem h1notS, hScard]
  let incS : Finset (G × Fin D) :=
    (S ×ˢ (Finset.univ : Finset (Fin D))).filter fun z => z.1 * g z.2 ∈ S
  let incS1 : Finset (G × Fin D) :=
    (S1 ×ˢ (Finset.univ : Finset (Fin D))).filter fun z => z.1 * g z.2 ∈ S1
  let out1 : Finset (G × Fin D) :=
    (S ×ˢ (Finset.univ : Finset (Fin D))).filter fun z => z.1 * g z.2 = 1
  let in1 : Finset (G × Fin D) :=
    (({1} : Finset G) ×ˢ (Finset.univ : Finset (Fin D))).filter fun z => z.1 * g z.2 ∈ S
  have hboundS : incS.card + 2 ≤ 2 * A.card := by
    have h : incS.card + 2 ≤ 2 * S.card :=
      GirthCount.incidence_le g hinv hfree S hSne (by omega)
    omega
  have hboundS1 : incS1.card ≤ 2 * A.card := by
    have h : incS1.card + 2 ≤ 2 * S1.card :=
      GirthCount.incidence_le g hinv hfree S1 (Finset.insert_nonempty 1 S) (by omega)
    omega
  have hout_eq_in : out1.card = in1.card := by
    refine Finset.card_bij (fun z _ => ((1 : G), z.2)) ?_ ?_ ?_
    · intro z hz
      simp only [out1, in1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.mem_singleton, and_true, true_and] at hz ⊢
      have hzg : z.1 = g z.2 := by
        calc
          z.1 = z.1 * (g z.2 * g z.2) := by rw [hinv z.2, mul_one]
          _ = (z.1 * g z.2) * g z.2 := by rw [mul_assoc]
          _ = g z.2 := by rw [hz.2, one_mul]
      simpa [hzg] using hz.1
    · intro z1 hz1 z2 hz2 heq
      simp only [out1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hz1 hz2
      have hi : z1.2 = z2.2 := (Prod.mk.inj heq).2
      have h1 : z1.1 = g z1.2 := by
        calc
          z1.1 = z1.1 * (g z1.2 * g z1.2) := by rw [hinv z1.2, mul_one]
          _ = (z1.1 * g z1.2) * g z1.2 := by rw [mul_assoc]
          _ = g z1.2 := by rw [hz1.2, one_mul]
      have h2 : z2.1 = g z2.2 := by
        calc
          z2.1 = z2.1 * (g z2.2 * g z2.2) := by rw [hinv z2.2, mul_one]
          _ = (z2.1 * g z2.2) * g z2.2 := by rw [mul_assoc]
          _ = g z2.2 := by rw [hz2.2, one_mul]
      exact Prod.ext (by rw [h1, h2, hi]) hi
    · intro w hw
      simp only [in1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.mem_singleton, and_true] at hw
      refine ⟨(g w.2, w.2), ?_, Prod.ext hw.1.symm rfl⟩
      simp only [out1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨?_, hinv w.2⟩
      simpa [hw.1] using hw.2
  have hdisj1 : Disjoint incS out1 := by
    rw [Finset.disjoint_left]
    intro z hzS hzOut
    simp only [incS, out1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hzS hzOut
    exact h1notS (hzOut.2 ▸ hzS.2)
  have hdisj2 : Disjoint (incS ∪ out1) in1 := by
    rw [Finset.disjoint_left]
    intro z hzU hzIn
    simp only [in1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_singleton, and_true] at hzIn
    rcases Finset.mem_union.mp hzU with hzS | hzOut
    · simp only [incS, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hzS
      exact h1notS (hzIn.1 ▸ hzS.1)
    · simp only [out1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hzOut
      exact h1notS (hzIn.1 ▸ hzOut.1)
  have hsubS1 : incS ∪ out1 ∪ in1 ⊆ incS1 := by
    intro z hz
    simp only [incS1, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_insert, and_true]
    rcases Finset.mem_union.mp hz with hzU | hzIn
    · rcases Finset.mem_union.mp hzU with hzS | hzOut
      · simp only [incS, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hzS
        exact ⟨Or.inr hzS.1, Or.inr hzS.2⟩
      · simp only [out1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hzOut
        exact ⟨Or.inr hzOut.1, Or.inl hzOut.2⟩
    · simp only [in1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.mem_singleton, and_true] at hzIn
      exact ⟨Or.inl hzIn.1, Or.inr hzIn.2⟩
  have hLU : incS.card + 2 * out1.card ≤ 2 * A.card := by
    have hcard_union : (incS ∪ out1 ∪ in1).card = incS.card + out1.card + in1.card := by
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    have hle := Finset.card_le_card hsubS1
    omega
  let spec : Finset ({v : G // v ≠ 1} × Fin D) :=
    (A ×ˢ (Finset.univ : Finset (Fin D))).filter fun x => x.1.val * g x.2 = 1
  let specIn : Finset ({v : G // v ≠ 1} × Fin D) :=
    (ThetaFrame.inside σ A).filter fun x => x.1.val * g x.2 = 1
  let normIn : Finset ({v : G // v ≠ 1} × Fin D) :=
    (ThetaFrame.inside σ A).filter fun x => ¬ x.1.val * g x.2 = 1
  have hinside_split : specIn.card + normIn.card = (ThetaFrame.inside σ A).card :=
    Finset.filter_card_add_filter_neg_card_eq_card
      (s := ThetaFrame.inside σ A) (p := fun x : {v : G // v ≠ 1} × Fin D => x.1.val * g x.2 = 1)
  have hnorm_card : normIn.card = incS.card := by
    refine Finset.card_bij (fun x _ => (x.1.val, x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [normIn, ThetaFrame.inside, incS, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true] at hx ⊢
      refine ⟨Finset.mem_image.mpr ⟨x.1, hx.1.1, rfl⟩, ?_⟩
      have hσ := (hnormal x hx.2).1
      rw [← hσ]
      exact Finset.mem_image.mpr ⟨(σ x).1, hx.1.2.2, rfl⟩
    · intro x1 _ x2 _ heq
      exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
    · intro z hz
      simp only [incS, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hz
      rcases Finset.mem_image.mp hz.1 with ⟨v, hvA, hvz⟩
      have hne1 : v.val * g z.2 ≠ 1 := by
        intro h1
        apply h1notS
        rw [← h1, hvz]
        exact hz.2
      have hσ := (hnormal (v, z.2) hne1).1
      have hσmem : (σ (v, z.2)).1 ∈ A := by
        have hval : (σ (v, z.2)).1.val ∈ S := by
          rw [hσ, hvz]
          exact hz.2
        rcases Finset.mem_image.mp hval with ⟨w, hwA, hwval⟩
        have hEq : (σ (v, z.2)).1 = w := Subtype.ext hwval.symm
        simpa [hEq] using hwA
      have hσne : σ (v, z.2) ≠ (v, z.2) := by
        intro hfix
        have hval : v.val = v.val * g z.2 := by
          simpa [hfix] using hσ
        exact hne z.2 (mul_eq_left.mp hval.symm)
      refine ⟨(v, z.2), ?_, Prod.ext hvz rfl⟩
      simp only [normIn, ThetaFrame.inside, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true]
      exact ⟨⟨hvA, hσne, hσmem⟩, hne1⟩
  have hspec_card : spec.card = out1.card := by
    refine Finset.card_bij (fun x _ => (x.1.val, x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [spec, out1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hx ⊢
      exact ⟨Finset.mem_image.mpr ⟨x.1, hx.1, rfl⟩, hx.2⟩
    · intro x1 _ x2 _ heq
      exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
    · intro z hz
      simp only [out1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hz
      rcases Finset.mem_image.mp hz.1 with ⟨v, hvA, hvz⟩
      refine ⟨(v, z.2), ?_, Prod.ext hvz rfl⟩
      simp only [spec, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨hvA, by simpa [hvz] using hz.2⟩
  have hspecIn_sub : specIn ⊆ spec := by
    intro x hx
    simp only [specIn, ThetaFrame.inside, spec, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  have htips_sub : ThetaFrame.tips σ A ⊆ spec := by
    intro x hx
    simp only [ThetaFrame.tips, spec, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hx ⊢
    refine ⟨hx.1, ?_⟩
    apply Decidable.byContradiction
    intro hne1
    have hσ := (hnormal x hne1).1
    have hval : x.1.val = x.1.val * g x.2 := by
      simpa [hx.2] using hσ
    exact hne x.2 (mul_eq_left.mp hval.symm)
  have hdisj_st : Disjoint specIn (ThetaFrame.tips σ A) := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [specIn, ThetaFrame.inside, ThetaFrame.tips, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true] at hxS hxT
    exact hxS.1.2.1 hxT.2
  have hspec_bound : specIn.card + (ThetaFrame.tips σ A).card ≤ spec.card := by
    rw [← Finset.card_union_of_disjoint hdisj_st]
    exact Finset.card_le_card (Finset.union_subset hspecIn_sub htips_sub)
  refine ⟨?_, ?_⟩
  · by_cases hEmpty : specIn = ∅
    · have h0 : specIn.card = 0 := by simp [hEmpty]
      omega
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hxData : (x.1 ∈ A ∧ σ x ≠ x ∧ (σ x).1 ∈ A) ∧ x.1.val * g x.2 = 1 := by
        simpa [specIn, ThetaFrame.inside] using hx
      have hy : σ x ∈ specIn := by
        simp only [specIn, ThetaFrame.inside, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true]
        refine ⟨⟨hxData.1.2.2, ?_, ?_⟩, hspecial x hxData.2⟩
        · intro hfix
          exact hxData.1.2.1 (by simpa [hinvσ x] using hfix.symm)
        · simpa [hinvσ x] using hxData.1.1
      have hpair_sub : ({x, σ x} : Finset _) ⊆ specIn := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have htwo : 2 ≤ specIn.card := by
        have hpair_card : ({x, σ x} : Finset _).card = 2 :=
          Finset.card_pair hxData.1.2.1.symm
        have hle := Finset.card_le_card hpair_sub
        omega
      omega
  · omega

#print axioms small

end CayleySmall
