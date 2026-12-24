import BoundaryRank

/-!
# Representatives for two trace families

A product signature records one closed trace family for each color.
Linear representative reduction preserves the least cost for every exterior family.
-/

namespace RailBridge.ShorePrice
open Finset
open scoped Classical symmDiff
noncomputable section

private theorem common_sum_ne_zero_iff
    {E : Type} [DecidableEq E]
    (D : Finset (Finset E)) (hD0 : ∅ ∈ D)
    (hDxor : ∀ S ∈ D, ∀ T ∈ D, S ∆ T ∈ D)
    (P Q : Finset E → Prop)
    (hP0 : P ∅) (hPxor : ∀ S T, P S → P T → P (S ∆ T))
    (hQ0 : Q ∅) (hQxor : ∀ S T, Q S → Q T → Q (S ∆ T)) :
    (∑ T : ↑D, if P T ∧ Q T then (1 : ZMod 2) else 0) ≠ 0 ↔
      ∀ T ∈ D, P T → Q T → T = ∅ := by
  classical
  constructor
  · intro hsum T hTD hPT hQT
    by_contra hT
    have hzero : (∑ U : ↑D, if P U ∧ Q U then (1 : ZMod 2) else 0) = 0 := by
      refine sum_involution (s := univ)
        (f := fun U : ↑D => if P U ∧ Q U then (1 : ZMod 2) else 0)
        (fun U _ => ⟨U.1 ∆ T,hDxor U.1 U.2 T hTD⟩) ?_ ?_ ?_ ?_
      · intro U _
        have hP : P (U.1 ∆ T) ↔ P U.1 := by
          constructor
          · intro h
            simpa [symmDiff_assoc] using hPxor (U.1 ∆ T) T h hPT
          · exact fun h => hPxor U.1 T h hPT
        have hQ : Q (U.1 ∆ T) ↔ Q U.1 := by
          constructor
          · intro h
            simpa [symmDiff_assoc] using hQxor (U.1 ∆ T) T h hQT
          · exact fun h => hQxor U.1 T h hQT
        simp only [hP,hQ]
        split_ifs <;> decide
      · intro U _ _ heq
        exact hT (symmDiff_eq_left.mp (congrArg Subtype.val heq))
      · exact fun _ _ => mem_univ _
      · intro U _
        apply Subtype.ext
        simp [symmDiff_assoc]
    exact hsum hzero
  · intro htrivial
    have honly : ∀ T : ↑D, P T ∧ Q T ↔ T.1 = ∅ := by
      intro T
      constructor
      · exact fun h => htrivial T T.2 h.1 h.2
      · intro h
        simpa [h] using And.intro hP0 hQ0
    simp_rw [honly]
    have heq : (univ.filter fun T : ↑D => T.1 = ∅) = {⟨∅,hD0⟩} := by
      ext T
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    have hsum :
        (∑ T ∈ (univ.filter fun T : ↑D => T.1 = ∅), (1 : ZMod 2)) = 1 := by
      rw [heq]
      simp
    rw [sum_filter] at hsum
    intro hzero
    exact zero_ne_one (hzero.symm.trans hsum)

/-- A bounded family preserves the least cost for each pair of exterior trace families. -/
theorem exists_product_representative
    {E ι : Type} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (D : Bool → Finset (Finset E))
    (hD0 : ∀ b, ∅ ∈ D b)
    (hDxor : ∀ b S, S ∈ D b → ∀ T, T ∈ D b → S ∆ T ∈ D b)
    (P : ι → Bool → Finset E → Prop)
    (hP0 : ∀ i b, P i b ∅)
    (hPxor : ∀ i b S T, P i b S → P i b T → P i b (S ∆ T))
    (c : ι → ℝ) (R : Finset ι) :
    ∃ R' ⊆ R,
      R'.card ≤ (D false).card * (D true).card ∧
      ∀ (Q : Bool → Finset E → Prop),
        (∀ b, Q b ∅) →
        (∀ b S T, Q b S → Q b T → Q b (S ∆ T)) →
        ∀ i ∈ R,
          (∀ b T, T ∈ D b → P i b T → Q b T → T = ∅) →
          ∃ j ∈ R',
            (∀ b T, T ∈ D b → P j b T → Q b T → T = ∅) ∧
            c j ≤ c i := by
  classical
  let W := (↑(D false) × ↑(D true)) → ZMod 2
  let signature : ι → W := fun i T =>
    if P i false T.1.1 ∧ P i true T.2.1 then 1 else 0
  obtain ⟨R',hR'R,hcard,hrep⟩ :=
    BoundaryRank.exists_weighted_representative_linear
      (K := ZMod 2) signature c R
  refine ⟨R',hR'R,?_,?_⟩
  · simpa [W,Module.finrank_pi,Fintype.card_prod,Fintype.card_coe] using hcard
  · intro Q hQ0 hQxor i hiR hi
    let exterior : W := fun T =>
      if Q false T.1.1 ∧ Q true T.2.1 then 1 else 0
    let L : W →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => dotProduct x exterior
        map_add' := fun x y => add_dotProduct x y exterior
        map_smul' := fun a x => smul_dotProduct a x exterior }
    have hL (k : ι) : L (signature k) ≠ 0 ↔
        ∀ b T, T ∈ D b → P k b T → Q b T → T = ∅ := by
      have hfactor : L (signature k) =
          (∑ T : ↑(D false),
            if P k false T ∧ Q false T then (1 : ZMod 2) else 0) *
          (∑ T : ↑(D true),
            if P k true T ∧ Q true T then (1 : ZMod 2) else 0) := by
        change (∑ T : ↑(D false) × ↑(D true),
          (if P k false T.1.1 ∧ P k true T.2.1 then (1 : ZMod 2) else 0) *
          if Q false T.1.1 ∧ Q true T.2.1 then 1 else 0) = _
        rw [Fintype.sum_prod_type,Fintype.sum_mul_sum]
        refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
        by_cases hPS : P k false S
        · by_cases hPT : P k true T
          · by_cases hQS : Q false S
            · by_cases hQT : Q true T <;> simp [hPS,hPT,hQS,hQT]
            · simp [hPS,hPT,hQS]
          · simp [hPS,hPT]
        · simp [hPS]
      rw [hfactor,mul_ne_zero_iff,
        common_sum_ne_zero_iff (D false) (hD0 false) (hDxor false)
          (P k false) (Q false) (hP0 k false) (hPxor k false)
          (hQ0 false) (hQxor false),
        common_sum_ne_zero_iff (D true) (hD0 true) (hDxor true)
          (P k true) (Q true) (hP0 k true) (hPxor k true)
          (hQ0 true) (hQxor true)]
      constructor
      · rintro ⟨hfalse,htrue⟩ b
        cases b
        · exact hfalse
        · exact htrue
      · intro h
        exact ⟨h false,h true⟩
    have hLi : L (signature i) ≠ 0 := (hL i).mpr hi
    obtain ⟨j,hjR',hLj,hcost⟩ := hrep L i hiR hLi
    exact ⟨j,hjR',(hL j).mp hLj,hcost⟩

#print axioms exists_product_representative
end
end RailBridge.ShorePrice
