import MenuPrices

/-!
# One weighted flag for a bilinear test

A vector on the left and a linear form on the right match when the value is nonzero.
One chain of subspaces suffices to test all the state prices at once.
-/

namespace RailBridge.Interface
open Finset
open scoped Matrix
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    {p : I → ℝ} {q : J → ℝ} {l : X → I} {r : Y → J} {R : X → Y → Prop}
    {a : X → ℝ} {b : Y → ℝ} {B : ℝ}

open Classical

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {x : X → M} {y : Y → M →ₗ[K] K} {c : X → Y → ℝ}

/-- The largest selected level of a flag with property P, with a common floor m. -/
def peak (D : Finset ℝ) (m : ℝ) (P : ℝ → Prop) : ℝ :=
  (insert m (D.filter P)).max' (insert_nonempty _ _)

theorem peak_mono (D : Finset ℝ) (m : ℝ) {P Q : ℝ → Prop} (h : ∀ t, P t → Q t) :
    peak D m P ≤ peak D m Q :=
  max'_le _ _ _ fun t ht => le_max' _ t
    (insert_subset_insert m (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,h z (mem_filter.mp hz).2⟩) ht)

theorem peak_le {D : Finset ℝ} {m z : ℝ} {P : ℝ → Prop}
    (h : m ≤ z) (h' : ∀ t ∈ D, P t → t ≤ z) : peak D m P ≤ z := by
  apply max'_le
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact h
  exact h' t (mem_filter.mp ht).1 (mem_filter.mp ht).2

/-- A common flag for all actions on the two sides of a cut.
At each level take the span of the left actions at or above that price. -/
theorem span_prices (u : X → ℝ) (v : Y → ℝ)
    (h : ∀ i j, y j (x i) ≠ 0 → u i ≤ v j) :
    ∃ (F : ℝ → Submodule K M) (D : Finset ℝ) (m : ℝ), Antitone F ∧
      (∀ i, u i ≤ peak D m (fun t => x i ∈ F t)) ∧
      (∀ j, peak D m (fun t => ¬ F t ≤ LinearMap.ker (y j)) ≤ v j) := by
  let F (t : ℝ) := Submodule.span K (x '' {i | t ≤ u i})
  let D := univ.image u
  let m := -∑ j, |v j|
  refine ⟨F,D,m,fun _ _ h' => Submodule.span_mono (Set.image_mono (fun i hi =>
    le_trans h' (show _ ≤ u i from hi))),?_,?_⟩
  · intro i
    apply le_max'
    apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_image_of_mem u (mem_univ i),
      Submodule.subset_span ⟨i,Set.mem_setOf.mpr (le_refl (u i)),rfl⟩⟩
  intro j
  apply peak_le
  · exact (neg_le_neg (single_le_sum (f := fun k => |v k|) (fun _ _ => abs_nonneg _)
      (mem_univ j))).trans (neg_abs_le _)
  intro t _ ht
  refine le_of_not_gt fun hn => ht ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  apply LinearMap.mem_ker.mpr
  by_contra hne
  exact not_le.mpr hn (le_trans (show t ≤ u i from hi) (h i j hne))

/-- A compatible pair pays at most its original price after the two adjustments. -/
theorem Pays.flag (h : Pays p q l r R c B) (hl : Function.Surjective l)
    (hr : Function.Surjective r) (hR : ∀ i j, R i j → y j (x i) ≠ 0)
    (hc : ∀ i j, R i j → c i j = a i + b j)
    (F : ℝ → Submodule K M) (D : Finset ℝ) (m : ℝ) :
    mean p q
      (menu hl (fun i => a i + peak D m (fun t => x i ∈ F t)))
      (menu hr (fun j => b j - peak D m (fun t => ¬ F t ≤ LinearMap.ker (y j)))) ≤ B := by
  apply h.menus hl hr
  intro i j hij
  rw [hc i j hij]
  have he := peak_mono D m (P := fun t => x i ∈ F t)
    (Q := fun t => ¬ F t ≤ LinearMap.ker (y j)) fun _ hi hk =>
      hR i j hij (LinearMap.mem_ker.mp (hk hi))
  linarith

private theorem flag_bound (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    (hR : ∀ i j, R i j ↔ y j (x i) ≠ 0) (hc : ∀ i j, R i j → c i j = a i + b j)
    (u : I → ℝ) (v : J → ℝ) (huv : ∀ i j, R i j → u (l i) + v (r j) ≤ c i j) :
    ∃ (F : ℝ → Submodule K M) (D : Finset ℝ) (m : ℝ), Antitone F ∧
    mean p q u v ≤ mean p q
      (menu hl (fun i => a i + peak D m (fun t => x i ∈ F t)))
      (menu hr (fun j => b j - peak D m (fun t => ¬ F t ≤ LinearMap.ker (y j)))) := by
  obtain ⟨F,D,m,hF,hu,hv⟩ := span_prices (x := x) (y := y)
    (fun i => u (l i) - a i) (fun j => b j - v (r j)) fun i j hij => by
      have h' := huv i j ((hR i j).mpr hij)
      rw [hc i j ((hR i j).mpr hij)] at h'
      dsimp only
      linarith
  refine ⟨F,D,m,hF,mean_le_menus hp hq hl hr ?_ ?_⟩
  · intro i
    linarith [hu i]
  · intro j
    linarith [hv j]

/-- A single flag suffices even if no initial coupling is known. -/
theorem pays_iff_flag (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    (hR : ∀ i j, R i j ↔ y j (x i) ≠ 0) (hc : ∀ i j, R i j → c i j = a i + b j) :
    Pays p q l r R c B ↔
    ∀ (F : ℝ → Submodule K M) (D : Finset ℝ) (m : ℝ), Antitone F →
    mean p q
      (menu hl (fun i => a i + peak D m (fun t => x i ∈ F t)))
      (menu hr (fun j => b j - peak D m (fun t => ¬ F t ≤ LinearMap.ker (y j)))) ≤ B := by
  refine ⟨fun h F D m _ => h.flag hl hr (fun i j => (hR i j).mp) hc F D m,fun h => ?_⟩
  apply pays_iff.mpr
  intro u v huv
  obtain ⟨F,D,m,hF,he⟩ := flag_bound hp hq hl hr hR hc u v huv
  exact he.trans (h F D m hF)

#print axioms span_prices
#print axioms pays_iff_flag

/-- One finite flag and a compatible coupling attain the same total price. -/
theorem optimal_flag (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    (hR : ∀ i j, R i j ↔ y j (x i) ≠ 0) (hc : ∀ i j, R i j → c i j = a i + b j)
    (h : Pays p q l r R c B) :
    ∃ z, ∃ (F : ℝ → Submodule K M) (D : Finset ℝ) (m : ℝ), Law p q l r R z ∧ Antitone F ∧
    (∑ e, z e * c e.val.1 e.val.2) = mean p q
      (menu hl (fun i => a i + peak D m (fun t => x i ∈ F t)))
      (menu hr (fun j => b j - peak D m (fun t => ¬ F t ≤ LinearMap.ker (y j)))) := by
  obtain ⟨z,u,v,hz,hu,he⟩ := optimal_prices h.bound
  obtain ⟨F,D,m,hF,hb⟩ := flag_bound hp hq hl hr hR hc u v hu
  have hp' : Pays p q l r R c (∑ e, z e * c e.val.1 e.val.2) := ⟨z,hz,le_rfl⟩
  exact ⟨z,F,D,m,hz,hF,le_antisymm (he.trans_le hb)
    (hp'.flag hl hr (fun i j => (hR i j).mp) hc F D m)⟩

/-- A flag in dimension n has at most n + 1 different subspaces. -/
theorem space_count [FiniteDimensional K M] {F : ℝ → Submodule K M} (hf : Antitone F)
    (D : Finset ℝ) : (D.image F).card ≤ Module.finrank K M + 1 := by
  rw [← card_range (Module.finrank K M + 1)]
  apply card_le_card_of_injOn (fun W : Submodule K M => Module.finrank K W)
  · intro W _
    exact mem_range.mpr (Nat.lt_succ_of_le W.finrank_le)
  intro U hU W hW he
  obtain ⟨s,_,rfl⟩ := mem_image.mp hU
  obtain ⟨t,_,rfl⟩ := mem_image.mp hW
  rcases le_total s t with h|h
  · exact (Submodule.eq_of_le_of_finrank_eq (hf h) he.symm).symm
  exact Submodule.eq_of_le_of_finrank_eq (hf h) he

#print axioms optimal_flag
#print axioms space_count

end
end RailBridge.Interface
