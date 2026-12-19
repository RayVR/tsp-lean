import CycleMetric

/-!
# Lower bound for nonconstant cuts in regular port graphs

Small shores have enough edges because the site graph is simple and regular.
A majority vote converts a cut size bound into a vertex separator bound.
-/

namespace CyclePorts

open Finset RailBridge

/-- A shore `T` has a boundary of `T.card * (k + 1 - T.card)` or more. -/
private theorem shore_cut_ge {V E : Type} {k : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E]
    (p : (E × Bool) ≃ (V × Fin k))
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (T : Finset V) :
    T.card * (k + 1 - T.card) ≤
      boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) (fun v => decide (v ∈ T)) := by
  have hcount :
      boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) (fun v => decide (v ∈ T)) =
        ∑ v ∈ T, (univ.filter fun i : Fin k => neighbor p v i ∉ T).card := by
    calc
      boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) (fun v => decide (v ∈ T))
          = ∑ e : E, ∑ b : Bool,
              if (p (e, b)).1 ∈ T ∧ (p (e, !b)).1 ∉ T then 1 else 0 := by
            refine sum_congr rfl fun e _ => ?_
            rw [Fintype.sum_bool]
            by_cases h0 : (p (e, false)).1 ∈ T <;> by_cases h1 : (p (e, true)).1 ∈ T <;>
              simp [jump, h0, h1]
      _ = ∑ x : E × Bool, if (p x).1 ∈ T ∧ (p (x.1, !x.2)).1 ∉ T then 1 else 0 :=
            (Fintype.sum_prod_type
              (fun x : E × Bool => if (p x).1 ∈ T ∧ (p (x.1, !x.2)).1 ∉ T then 1 else 0)).symm
      _ = ∑ x : E × Bool, if (p x).1 ∈ T ∧ neighbor p (p x).1 (p x).2 ∉ T then 1 else 0 := by
            refine sum_congr rfl fun x _ => ?_
            have hnb : neighbor p (p x).1 (p x).2 = (p (x.1, !x.2)).1 := by
              simp [neighbor]
            simp only [hnb]
      _ = ∑ y : V × Fin k, if y.1 ∈ T ∧ neighbor p y.1 y.2 ∉ T then 1 else 0 :=
            Equiv.sum_comp p
              (fun y : V × Fin k => if y.1 ∈ T ∧ neighbor p y.1 y.2 ∉ T then 1 else 0)
      _ = ∑ v : V, ∑ i : Fin k, if v ∈ T ∧ neighbor p v i ∉ T then 1 else 0 :=
            Fintype.sum_prod_type
              (fun y : V × Fin k => if y.1 ∈ T ∧ neighbor p y.1 y.2 ∉ T then 1 else 0)
      _ = ∑ v ∈ T, ∑ i : Fin k, if neighbor p v i ∉ T then 1 else 0 := by
            have hite (v : V) :
                (∑ i : Fin k, if v ∈ T ∧ neighbor p v i ∉ T then 1 else 0) =
                  if v ∈ T then ∑ i : Fin k, (if neighbor p v i ∉ T then 1 else 0) else 0 := by
              by_cases hv : v ∈ T <;> simp [hv]
            simp_rw [hite]
            rw [sum_ite_mem, univ_inter]
      _ = ∑ v ∈ T, (univ.filter fun i : Fin k => neighbor p v i ∉ T).card := by
            simp_rw [card_filter]
  have hdeg (v : V) (hv : v ∈ T) :
      k + 1 - T.card ≤ (univ.filter fun i : Fin k => neighbor p v i ∉ T).card := by
    let inT : Finset (Fin k) := univ.filter fun i : Fin k => neighbor p v i ∈ T
    have hsplit :
        inT.card + (univ.filter fun i : Fin k => neighbor p v i ∉ T).card = k := by
      simpa only [inT, card_univ, Fintype.card_fin] using
        filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin k)))
          (p := fun i : Fin k => neighbor p v i ∈ T)
    have hsub : inT.image (neighbor p v) ⊆ T.erase v := by
      intro w hw
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hw
      refine mem_erase.mpr ⟨?_, (mem_filter.mp hi').2⟩
      intro heq
      have hmem : neighbor p v i ∈ neighbors p v := mem_image_of_mem (neighbor p v) (mem_univ i)
      rw [heq] at hmem
      exact hn v hmem
    have hin : inT.card ≤ (T.erase v).card := by
      simpa only [card_image_of_injective _ (hi v)] using card_le_card hsub
    have herase : (T.erase v).card + 1 = T.card := card_erase_add_one hv
    omega
  rw [hcount]
  calc
    T.card * (k + 1 - T.card)
        = ∑ _v ∈ T, (k + 1 - T.card) := by simp
    _ ≤ ∑ v ∈ T, (univ.filter fun i : Fin k => neighbor p v i ∉ T).card :=
          sum_le_sum fun v hv => hdeg v hv

/-- Every nonconstant Boolean cut has a boundary of `k` or more. -/
theorem regular_cut {V E : Type} {k : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [NeZero k]
    (p : (E × Bool) ≃ (V × Fin k)) (hk : 4 ≤ k)
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (hcut : ∀ S : Finset V, 4 ≤ S.card → 4 ≤ Sᶜ.card →
      5 * (k / 2) < boundary (fun e => ((p (e,false)).1,(p (e,true)).1))
        (fun v => decide (v ∈ S))) :
    ∀ f : V → Bool, PathSubtour.Nonconstant f →
      k ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f := by
  intro f hf
  let S : Finset V := univ.filter fun v => f v = true
  have hf_eq : f = fun v => decide (v ∈ S) := by
    funext v
    cases h : f v <;> simp [S, h]
  obtain ⟨u,hu⟩ := both_colors f hf true
  obtain ⟨v,hv⟩ := both_colors f hf false
  have hS_pos : 1 ≤ S.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hSc_pos : 1 ≤ Sᶜ.card := card_pos.mpr ⟨v, mem_compl.mpr (by simp [S,hv])⟩
  have hcompl :
      boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) (fun v => decide (v ∈ Sᶜ)) =
        boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) (fun v => decide (v ∈ S)) := by
    refine sum_congr rfl fun e _ => ?_
    by_cases h0 : (p (e, false)).1 ∈ S <;> by_cases h1 : (p (e, true)).1 ∈ S <;>
      simp [jump, h0, h1]
  rw [hf_eq]
  by_cases hS4 : 4 ≤ S.card
  · by_cases hSc4 : 4 ≤ Sᶜ.card
    · have hlt := hcut S hS4 hSc4
      omega
    · have hle := shore_cut_ge p hi hn Sᶜ
      rw [hcompl] at hle
      have h123 : Sᶜ.card = 1 ∨ Sᶜ.card = 2 ∨ Sᶜ.card = 3 := by omega
      rcases h123 with h | h | h <;> rw [h] at hle <;> omega
  · have hle := shore_cut_ge p hi hn S
    have h123 : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases h123 with h | h | h <;> rw [h] at hle <;> omega

#print axioms regular_cut

/-- Large cuts give the separator condition of `six_sites`. -/
theorem separator_of_cut {V E : Type} {k : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [NeZero k]
    (p : (E × Bool) ≃ (V × Fin k))
    (hcut : ∀ S : Finset V, 4 ≤ S.card → 4 ≤ Sᶜ.card →
      5 * (k / 2) < boundary (fun e => ((p (e, false)).1, (p (e, true)).1))
        (fun v => decide (v ∈ S))) :
    ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (neighbors p v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card := by
  intro A B hAB hno hA hB
  let cE : E → Bool := fun e => decide ((p (e, false)).1 ∈ A ∨ (p (e, true)).1 ∈ A)
  let r : V → ℕ := fun v => ∑ i : Fin k, jump false (cE (p.symm (v, i)).1)
  let S : Finset V := univ.filter fun v => k / 2 < r v
  let f : V → Bool := fun v => decide (v ∈ S)
  have hmem (e : E) (b : Bool) : (p (e, !b)).1 ∈ neighbors p (p (e, b)).1 := by
    refine mem_image.mpr ⟨(p (e, b)).2, mem_univ _, ?_⟩
    simp [neighbor]
  have hcA (v : V) (hv : v ∈ A) (i : Fin k) : cE (p.symm (v, i)).1 = true := by
    rcases ht : p.symm (v, i) with ⟨e, b⟩
    have hpe : (p (e, b)).1 = v := congrArg Prod.fst (ht ▸ Equiv.apply_symm_apply p (v, i))
    refine decide_eq_true ?_
    cases b
    · exact Or.inl (hpe.symm ▸ hv)
    · exact Or.inr (hpe.symm ▸ hv)
  have hcB (v : V) (hv : v ∈ B) (i : Fin k) : cE (p.symm (v, i)).1 = false := by
    rcases ht : p.symm (v, i) with ⟨e, b⟩
    have hpe : (p (e, b)).1 = v := congrArg Prod.fst (ht ▸ Equiv.apply_symm_apply p (v, i))
    refine decide_eq_false ?_
    cases b <;> rintro (h | h)
    · exact disjoint_left.mp hAB (hpe ▸ h) hv
    · exact disjoint_left.mp (hno _ h) (hpe ▸ hmem e true) hv
    · exact disjoint_left.mp (hno _ h) (hpe ▸ hmem e false) hv
    · exact disjoint_left.mp hAB (hpe ▸ h) hv
  have hAS : A ⊆ S := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hrv : r v = k := by
      simp [r, hcA v hv, jump]
    have hk : 0 < k := NeZero.pos k
    omega
  have hBS : B ⊆ Sᶜ := by
    intro v hv
    refine mem_compl.mpr ?_
    intro hvS
    have hrv : r v = 0 := by
      simp [r, hcB v hv, jump]
    have hlt := (mem_filter.mp hvS).2
    omega
  have hS : 4 ≤ S.card := hA.trans (card_le_card hAS)
  have hSc : 4 ≤ Sᶜ.card := hB.trans (card_le_card hBS)
  have hbound : boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) f ≤
      ∑ v : V, ∑ i : Fin k, jump (f v) (cE (p.symm (v, i)).1) := by
    have htri (x y z : Bool) : jump x y ≤ jump y z + jump x z := by
      cases x <;> cases y <;> cases z <;> decide
    calc
      boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) f
          ≤ ∑ e : E, ∑ b : Bool, jump (f (p (e, b)).1) (cE e) := by
            refine sum_le_sum fun e _ => ?_
            rw [Fintype.sum_bool]
            exact htri _ _ _
      _ = ∑ x : E × Bool, jump (f (p x).1) (cE x.1) :=
            (Fintype.sum_prod_type (fun x : E × Bool => jump (f (p x).1) (cE x.1))).symm
      _ = ∑ y : V × Fin k, jump (f y.1) (cE (p.symm y).1) := by
            simpa only [Equiv.symm_apply_apply] using
              Equiv.sum_comp p (fun y : V × Fin k => jump (f y.1) (cE (p.symm y).1))
      _ = ∑ v : V, ∑ i : Fin k, jump (f v) (cE (p.symm (v, i)).1) :=
            Fintype.sum_prod_type (fun y : V × Fin k => jump (f y.1) (cE (p.symm y).1))
  have hm0 (v : V) (hv : v ∈ A ∪ B) :
      ∑ i : Fin k, jump (f v) (cE (p.symm (v, i)).1) = 0 := by
    rcases mem_union.mp hv with hvA | hvB
    · have hf : f v = true := decide_eq_true (hAS hvA)
      simp [hf, hcA v hvA, jump]
    · have hf : f v = false := decide_eq_false (mem_compl.mp (hBS hvB))
      simp [hf, hcB v hvB, jump]
  have hmle (v : V) :
      ∑ i : Fin k, jump (f v) (cE (p.symm (v, i)).1) ≤ k / 2 := by
    by_cases hv : v ∈ S
    · have hf : f v = true := decide_eq_true hv
      have hlt : k / 2 < r v := (mem_filter.mp hv).2
      have htot : r v + ∑ i : Fin k, jump true (cE (p.symm (v, i)).1) = k := by
        rw [← sum_add_distrib]
        have h1 (b : Bool) : jump false b + jump true b = 1 := by cases b <;> decide
        simp [h1]
      rw [hf]
      omega
    · have hf : f v = false := decide_eq_false hv
      have hle : ¬ k / 2 < r v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [hf]
      change r v ≤ k / 2
      omega
  have hsum : ∑ v : V, ∑ i : Fin k, jump (f v) (cE (p.symm (v, i)).1) ≤
      (A ∪ B)ᶜ.card * (k / 2) := by
    rw [← sum_add_sum_compl (A ∪ B)]
    rw [sum_eq_zero fun v hv => hm0 v hv, zero_add]
    calc
      ∑ v ∈ (A ∪ B)ᶜ, ∑ i : Fin k, jump (f v) (cE (p.symm (v, i)).1)
          ≤ ∑ _v ∈ (A ∪ B)ᶜ, (k / 2) := sum_le_sum fun v _ => hmle v
      _ = (A ∪ B)ᶜ.card * (k / 2) := by simp
  have hlt : 5 * (k / 2) < (A ∪ B)ᶜ.card * (k / 2) :=
    lt_of_lt_of_le (hcut S hS hSc) (hbound.trans hsum)
  exact Nat.lt_of_mul_lt_mul_right hlt

#print axioms separator_of_cut

open RailMixture TSPRealTours

variable {V E : Type} {k : ℕ} [NeZero k]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (p : (E × Bool) ≃ (V × Fin k))
    (C : Equiv.Perm (E × Bool))
    (hC : ∀ j, p (C j) = ((p j).1,(p j).2 + 1))

include hC

/-- A direct cut test for all lengths. For pentagons the bound is eleven. -/
theorem tour_of_large_cuts {W : Type} [Fintype W] [DecidableEq W] [Nontrivial W]
    (hk : 4 ≤ k)
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ neighbors p v).card ≤ 1)
    (hcut : ∀ S : Finset V, 4 ≤ S.card → 4 ≤ Sᶜ.card →
      5 * (k / 2) < boundary (fun e => ((p (e,false)).1,(p (e,true)).1))
        (fun v => decide (v ∈ S)))
    (r : W) (L : E → List W) (hcover : ∀ v, ∃ e, v ∈ L e)
    (hL : ∀ e, 2 ≤ (L e).length)
    (c : W → W → ℝ) (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * ((∑ e, line c (L e)) + portSum r L C c / 2) :=
  cycle_four_thirds p C hC hk hi hn hg (separator_of_cut p hcut)
    (fun _ => regular_cut p hk hi hn hcut) r L hcover hL c cs cz ct

#print axioms tour_of_large_cuts

end CyclePorts
