import RepairPack

/-!
# Integral capacities between two limits

Decrease the capacities to a minimum total. Each edge above its lower limit is in a tight set.
The union of the tight sets gives the total capacity.
-/

namespace RailBridge

open Finset

variable {E : Type} [Fintype E] [DecidableEq E]

theorem capacity_interval (r : Finset E → ℕ)
    (hr : ∀ P Q, r P + r Q ≤ r (P ∪ Q) + r (P ∩ Q))
    (b u : E → ℕ) (hbu : ∀ e, b e ≤ u e)
    (hu : ∀ P, r P ≤ ∑ e ∈ P, u e)
    (hb : ∀ P, r P + (∑ e ∈ Pᶜ, b e) ≤ r univ) :
    ∃ x : E → ℕ, (∀ e, b e ≤ x e) ∧ (∀ e, x e ≤ u e) ∧
      (∀ P, r P ≤ ∑ e ∈ P, x e) ∧ (∑ e, x e) = r univ := by
  classical
  have hex : ∃ n, ∃ x : E → ℕ, (∀ e, b e ≤ x e) ∧ (∀ e, x e ≤ u e) ∧
      (∀ P, r P ≤ ∑ e ∈ P, x e) ∧ (∑ e, x e) = n :=
    ⟨_,u,hbu,fun _ => le_rfl,hu,rfl⟩
  obtain ⟨x,hb',hu',hx,hmin⟩ := Nat.find_spec hex
  refine ⟨x,hb',hu',hx,le_antisymm ?_ (hx univ)⟩
  let T := univ.filter fun A : Finset E => r A = ∑ e ∈ A, x e
  have ht : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simpa using hx ∅⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image T card ht
  have ha := (mem_filter.mp hA).2
  have hout (e) (he : e ∈ Aᶜ) : x e = b e := by
    by_contra hn
    have hlt : b e < x e := (hb' e).lt_of_ne (Ne.symm hn)
    let w := fun f => if f = e then x f - 1 else x f
    have hw (f) : w f ≤ x f := by unfold w; split <;> omega
    have hb'' (f) : b f ≤ w f := by
      by_cases he' : f = e
      · subst f
        simp [w]
        omega
      simpa [w,he'] using hb' f
    have hfail : ¬∀ P, r P ≤ ∑ f ∈ P, w f := by
      intro h
      have hs := sum_lt_sum (s := univ) (fun f _ => hw f)
        ⟨e,mem_univ _,by simp [w]; omega⟩
      rw [hmin] at hs
      exact Nat.find_min hex hs ⟨w,hb'',fun f => (hw f).trans (hu' f),h,rfl⟩
    push_neg at hfail
    obtain ⟨Q,hq⟩ := hfail
    have heq : e ∈ Q := by
      apply Classical.byContradiction
      intro h
      have hsame : ∑ f ∈ Q, w f = ∑ f ∈ Q, x f :=
        sum_congr rfl fun f hf => if_neg (fun eq : f = e => h (eq ▸ hf))
      rw [hsame] at hq
      exact (not_lt_of_ge (hx Q)) hq
    have hchange := sum_replace x w e Q heq (fun f hf => if_neg hf)
    have hw' : w e = x e - 1 := if_pos rfl
    have hQ : r Q = ∑ f ∈ Q, x f := by have := hx Q; omega
    have hsub : A ∪ Q ∈ T := by
      have h := hr A Q
      rw [ha,hQ,← sum_union_inter] at h
      exact mem_filter.mpr ⟨mem_univ _,le_antisymm (hx _) (by have := hx (A ∩ Q); omega)⟩
    have hs : A ∪ Q = A := (eq_of_subset_of_card_le subset_union_left (hmax _ hsub)).symm
    exact (mem_compl.mp he) (hs ▸ mem_union_right A heq)
  rw [← sum_add_sum_compl A x,← ha,sum_congr rfl hout]
  exact hb A

#print axioms capacity_interval

end RailBridge
