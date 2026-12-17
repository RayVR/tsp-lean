import ChainMarks

/-!
Paired swaps are symmetries of the fixed involution.
Only a bounded number of paired swaps can change a small edge set.
-/

namespace TerminalChains
open Finset OddConditioning

variable {V : Type} [Fintype V] [DecidableEq V]

private def pairSwap (u v : V) (τ : V → V) : Equiv.Perm V :=
  (Equiv.swap u v).trans (Equiv.swap (τ u) (τ v))

omit [Fintype V] in
private theorem pairSwap_data {τ : V → V} (hτ : Function.Involutive τ)
    {U B : Finset V} (hUB : Disjoint U B)
    (hUτ : ∀ x ∈ U, τ x ∈ U) (hBτ : ∀ x ∈ B, τ x ∈ B)
    (hUfix : ∀ x ∈ U, τ x ≠ x) (hBfix : ∀ x ∈ B, τ x ≠ x)
    (u : ↥U) (v : ↥B) :
    pairSwap (u : V) (v : V) τ ∈ symmetry τ ∧
    Function.Involutive (pairSwap (u : V) (v : V) τ) ∧
    pairSwap (u : V) (v : V) τ u = v ∧
    (∀ x : V, x ≠ u → x ≠ τ u → x ≠ v → x ≠ τ v →
      pairSwap (u : V) (v : V) τ x = x) := by
  have huv : (u : V) ≠ v := fun e => Finset.disjoint_left.mp hUB u.property (e ▸ v.property)
  have huτ : τ u ≠ u := hUfix u u.property
  have hvτ : τ v ≠ v := hBfix v v.property
  have hτuU : τ u ∈ U := hUτ u u.property
  have hτvB : τ v ∈ B := hBτ v v.property
  have huτv : (u : V) ≠ τ v := fun e => Finset.disjoint_left.mp hUB u.property (e ▸ hτvB)
  have hτuv : τ u ≠ (v : V) := fun e => Finset.disjoint_left.mp hUB hτuU (e ▸ v.property)
  have hτuτv : τ u ≠ τ v := hτ.injective.ne huv
  have hu : pairSwap (u : V) (v : V) τ u = v := by
    simp only [pairSwap, Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτuv) (Ne.symm hvτ)
  have hv : pairSwap (u : V) (v : V) τ v = u := by
    simp only [pairSwap, Equiv.trans_apply, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm huτ) huτv
  have hτu : pairSwap (u : V) (v : V) τ (τ u) = τ v := by
    simp only [pairSwap, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne huτ hτuv, Equiv.swap_apply_left]
  have hτv : pairSwap (u : V) (v : V) τ (τ v) = τ u := by
    simp only [pairSwap, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm huτv) hvτ, Equiv.swap_apply_right]
  have hfix (x : V) (a : x ≠ u) (b : x ≠ τ u) (c : x ≠ v) (d : x ≠ τ v) :
      pairSwap (u : V) (v : V) τ x = x := by
    simp only [pairSwap, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne a c,
      Equiv.swap_apply_of_ne_of_ne b d]
  refine ⟨?_, ?_, hu, hfix⟩
  · intro x
    by_cases a : x = u
    · subst x
      rw [hu, hτu]
    by_cases b : x = τ u
    · subst x
      rw [hτ u, hu, hτu, hτ v]
    by_cases c : x = v
    · subst x
      rw [hv, hτv]
    by_cases d : x = τ v
    · subst x
      rw [hτ v, hv, hτv, hτ u]
    rw [hfix x a b c d,
      hfix (τ x) (fun e => b (hτ.eq_iff.mp e)) (hτ.injective.ne a)
        (fun e => d (hτ.eq_iff.mp e)) (hτ.injective.ne c)]
  · intro x
    by_cases a : x = u
    · subst x
      rw [hu, hv]
    by_cases b : x = τ u
    · subst x
      rw [hτu, hτv]
    by_cases c : x = v
    · subst x
      rw [hv, hu]
    by_cases d : x = τ v
    · subst x
      rw [hτv, hτu]
    rw [hfix x a b c d, hfix x a b c d]

/-- Paired swaps are symmetries of the involution. The cardinal bound applies to each small edge set. -/
theorem exists_swap_family {τ : V → V} (hτ : Function.Involutive τ)
    (U B : Finset V) (hUB : Disjoint U B)
    (hUfix : ∀ x ∈ U, τ x ≠ x) (hBfix : ∀ x ∈ B, τ x ≠ x)
    (hUτ : ∀ x ∈ U, τ x ∈ U) (hBτ : ∀ x ∈ B, τ x ∈ B) :
    ∃ σ : (↥U × ↥B) → Equiv.Perm V,
      (∀ j, σ j ∈ symmetry τ) ∧
      (∀ j, Function.Involutive (σ j)) ∧
      (∀ j, σ j j.1.val = j.2.val) ∧
      (∀ j x, x ≠ j.1.val → x ≠ τ j.1.val → x ≠ j.2.val → x ≠ τ j.2.val →
        σ j x = x) ∧
      ∀ (d : ℕ) (S : Finset (V × V)), S.card ≤ d →
        (univ.filter (fun j => S.image ((σ j).prodCongr (σ j)) ≠ S)).card ≤
          4 * d * Fintype.card V := by
  let σ : (↥U × ↥B) → Equiv.Perm V :=
    fun j => pairSwap j.1.val j.2.val τ
  have hdata (j : ↥U × ↥B) :=
    pairSwap_data hτ hUB hUτ hBτ hUfix hBfix j.1 j.2
  refine ⟨σ, fun j => (hdata j).1, fun j => (hdata j).2.1,
    fun j => (hdata j).2.2.1, fun j => (hdata j).2.2.2, ?_⟩
  intro d S hSd
  let C := covered S
  let T := C ∪ C.image τ
  let UT : Finset ↥U := univ.filter (fun u => u.val ∈ T)
  let BT : Finset ↥B := univ.filter (fun v => v.val ∈ T)
  let bad : Finset (↥U × ↥B) :=
    univ.filter (fun j => S.image ((σ j).prodCongr (σ j)) ≠ S)
  have unchanged (j : ↥U × ↥B) (hu : j.1.val ∉ T) (hv : j.2.val ∉ T) :
      S.image ((σ j).prodCongr (σ j)) = S := by
    have huC : j.1.val ∉ C := fun h => hu (mem_union_left _ h)
    have hvC : j.2.val ∉ C := fun h => hv (mem_union_left _ h)
    have hτuC : τ j.1.val ∉ C := fun h => hu (mem_union_right _
      (mem_image.mpr ⟨τ j.1.val, h, hτ j.1.val⟩))
    have hτvC : τ j.2.val ∉ C := fun h => hv (mem_union_right _
      (mem_image.mpr ⟨τ j.2.val, h, hτ j.2.val⟩))
    calc
      S.image ((σ j).prodCongr (σ j)) = S.image id := by
        apply image_congr
        intro e he
        rcases e with ⟨a, b⟩
        have he1 : a ∈ C := mem_covered.mpr ⟨b, Or.inl he⟩
        have he2 : b ∈ C := mem_covered.mpr ⟨a, Or.inr he⟩
        have hfix := (hdata j).2.2.2
        change (σ j a, σ j b) = (a, b)
        apply Prod.ext
        · dsimp only [σ]
          exact hfix a (ne_of_mem_of_not_mem he1 huC) (ne_of_mem_of_not_mem he1 hτuC)
            (ne_of_mem_of_not_mem he1 hvC) (ne_of_mem_of_not_mem he1 hτvC)
        · dsimp only [σ]
          exact hfix b (ne_of_mem_of_not_mem he2 huC) (ne_of_mem_of_not_mem he2 hτuC)
            (ne_of_mem_of_not_mem he2 hvC) (ne_of_mem_of_not_mem he2 hτvC)
      _ = S := image_id
  have hbad : bad ⊆ (UT ×ˢ univ) ∪ (univ ×ˢ BT) := by
    intro j hj
    have hjne := (mem_filter.mp hj).2
    by_cases hu : j.1.val ∈ T
    · exact mem_union_left _ (mem_product.mpr ⟨by simp [UT, hu], mem_univ _⟩)
    by_cases hv : j.2.val ∈ T
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, by simp [BT, hv]⟩)
    exact (hjne (unchanged j hu hv)).elim
  have hUT : UT.card ≤ T.card := by
    rw [← card_image_of_injective UT Subtype.val_injective]
    apply card_le_card
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hu).2
  have hBT : BT.card ≤ T.card := by
    rw [← card_image_of_injective BT Subtype.val_injective]
    apply card_le_card
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hv).2
  have hT : T.card ≤ 4 * d := by
    calc
      T.card ≤ C.card + (C.image τ).card := card_union_le _ _
      _ ≤ C.card + C.card := Nat.add_le_add_left card_image_le _
      _ ≤ 4 * d := by
        have hc : C.card ≤ 2 * S.card := by
          simpa only [C] using covered_card_le S
        omega
  have hUBcard : U.card + B.card ≤ Fintype.card V := by
    rw [← card_union_of_disjoint hUB]
    exact card_le_univ _
  calc
    bad.card ≤ ((UT ×ˢ univ) ∪ (univ ×ˢ BT)).card := card_le_card hbad
    _ ≤ (UT ×ˢ (univ : Finset ↥B)).card +
        ((univ : Finset ↥U) ×ˢ BT).card := card_union_le _ _
    _ = UT.card * B.card + U.card * BT.card := by simp [card_product]
    _ ≤ T.card * B.card + U.card * T.card :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hUT) (Nat.mul_le_mul_left _ hBT)
    _ = T.card * (B.card + U.card) := by
      rw [Nat.mul_add, Nat.mul_comm U.card T.card]
    _ ≤ (4 * d) * (B.card + U.card) := Nat.mul_le_mul_right _ hT
    _ ≤ (4 * d) * Fintype.card V :=
      Nat.mul_le_mul_left _ (by simpa [Nat.add_comm] using hUBcard)
    _ = 4 * d * Fintype.card V := by rw [Nat.mul_assoc]

#print axioms exists_swap_family

end TerminalChains
