import TerminalColors

/-!
# The cost of isolated vertices for the edge test

Each vertex in the specified set has no incident edge between distinct vertices.
If the set is full, one vertex is free. Each other vertex costs one unit.
-/

namespace RailBridge
open Finset
noncomputable section

variable {I V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]
    {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {b : E → ℝ} {A : I → Finset V}

theorem isolation_budget (hr : PartitionBounds (fun _ : I => g) S p b)
    (hp : ∀ i, 0 ≤ p i) (P : Finset E)
    (ha : ∀ i, ∀ e ∈ S i, (g e).1 ≠ (g e).2 → (g e).1 ∉ A i ∧ (g e).2 ∉ A i)
    (hP : ∀ e ∉ P, (g e).1 = (g e).2) :
    (∑ v, ∑ i, if v ∈ A i then p i else 0) ≤
      (∑ e ∈ P, b e) + ∑ i, if A i = univ then p i else 0 := by
  classical
  have hex (i : I) : ∃ v, A i ≠ univ → v ∉ A i := by
    by_cases h : A i = univ
    · exact ⟨Classical.arbitrary V, fun hn => (hn h).elim⟩
    obtain ⟨v,hv⟩ : ∃ v, v ∉ A i := by
      by_contra! hc
      exact h (eq_univ_of_forall hc)
    exact ⟨v,fun _ => hv⟩
  choose a hv using hex
  let f (i : I) (v : V) := if v ∈ A i then v else a i
  have hc (i e) (he : e ∈ S i ∨ e ∉ P) : f i (g e).1 = f i (g e).2 := by
    by_cases h : (g e).1 = (g e).2
    · rw [h]
    obtain ⟨h₁,h₂⟩ := ha i e (he.resolve_right (fun hn => h (hP e hn))) h
    simp [f,h₁,h₂]
  rw [sum_comm]
  refine le_trans ?_ (add_le_add_right (hr P f hc) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hs : insert (a i) (A i) ⊆ univ.image (f i) := by
    intro v h
    refine mem_image.mpr ⟨v,mem_univ _,?_⟩
    rcases mem_insert.mp h with rfl|h
    · simp [f]
    · exact if_pos h
  have hi := card_le_card hs
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  split
  · next he =>
      rw [insert_eq_of_mem (show a i ∈ A i by simp [he])] at hi
      nth_rw 3 [← mul_one (p i)]
      rw [← mul_add,← Nat.cast_one (R := ℝ),← Nat.cast_add]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (hp i)
  · next he =>
      rw [card_insert_of_not_mem (hv i he)] at hi
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (hp i)

#print axioms isolation_budget
end
end RailBridge

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → Option V × Option V}

theorem interior_nonloops (hg : Quartic g) (r : V) :
    (univ.filter fun d => (interior g r d).1 ≠ (interior g r d).2).card + 2 =
      2 * Fintype.card V := by
  classical
  let P := univ.filter fun d => (interior g r d).1 ≠ (interior g r d).2
  have he (d : E) : (∑ v, if d ∈ star g v then 1 else 0 : ℕ) =
      (if d ∈ P then 2 else 0) + (if d ∈ star g none then 2 else 0) := by
    have hcount : (univ.filter fun v => d ∈ star g v) =
        if (g d).1 = (g d).2 then ∅ else {(g d).1,(g d).2} := by
      ext v
      by_cases h : (g d).1 = (g d).2
      · simp [star,h]
      rw [if_neg h]
      simp only [star,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      by_cases hu : (g d).1 = v
      · subst v
        simp [Ne.symm h]
      by_cases hv : (g d).2 = v
      · subst v
        simp [h]
      simp [hu,hv,Ne.symm hu,Ne.symm hv]
    rw [← sum_filter,hcount,sum_const,nsmul_eq_mul,mul_one]
    by_cases hn : (g d).1 = (g d).2
    · have hh : (interior g r d).1 = (interior g r d).2 := by
        rcases ht : g d with ⟨_|u,_|v⟩ <;> simp_all [interior]
      simp [hn,P,star,hh]
    rw [if_neg hn,card_pair hn]
    rcases ht : g d with ⟨_|u,_|v⟩ <;> simp [P,interior,star,ht] at hn ⊢
    simp [hn]
  have hd (v : Option V) : (∑ d, if d ∈ star g v then 1 else 0 : ℕ) = 4 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,hg.degree]
    norm_num
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun d _ => he d)
  rw [sum_comm] at h
  simp_rw [hd] at h
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_option,sum_add_distrib,
    ← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    univ_inter,univ_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hg.degree] at h
  push_cast at h
  change P.card + 2 = _
  omega

#print axioms interior_nonloops
end
end RailBridge.Paired
