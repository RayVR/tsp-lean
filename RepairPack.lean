import RepairRank
import RepairSpend

/-!
# Integral completions with a common edge budget

Each state has its own vertex set and free graph. Each edge has a capacity for repairs.
The joint rank test gives a direct assignment.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I E : Type} {V : I → Type} [Fintype I] [Fintype E] [DecidableEq E]
    {g : (i : I) → E → V i × V i} {S : I → Finset E} {b : E → ℕ}

omit [Fintype E] in
theorem sum_replace {X : Type} [Fintype X] [DecidableEq X]
    (v w : X → ℕ) (x : X) (T : Finset X) (hx : x ∈ T)
    (h : ∀ y, y ≠ x → w y = v y) :
    (∑ y ∈ T, w y) + v x = (∑ y ∈ T, v y) + w x := by
  have hrest : ∑ y ∈ T.erase x, w y = ∑ y ∈ T.erase x, v y :=
    sum_congr rfl fun y hy => h y (mem_erase.mp hy).1
  have hw := T.sum_erase_add w hx
  have hv := T.sum_erase_add v hx
  omega

private theorem repair_decrease [DecidableEq I]
    (hall : ∀ i, Connected (g i) univ)
    (h : ∀ P, (∑ i, repairRank (g i) (S i) P) ≤ ∑ e ∈ P, b e)
    (i : I) (e : E) (he : 0 < b e)
    (hspend : ∀ P, e ∈ P → (∑ j, repairRank (g j) (S j) P) = ∑ f ∈ P, b f →
      repairRank (g i) (S i) (P.erase e) < repairRank (g i) (S i) P) (P : Finset E) :
    (∑ j, repairRank (g j) (if j = i then insert e (S j) else S j) P) ≤
      ∑ f ∈ P, if f = e then b f - 1 else b f := by
  let d := fun j => repairRank (g j) (S j) P
  let v := fun j => repairRank (g j) (if j = i then insert e (S j) else S j) P
  let t := fun f => if f = e then b f - 1 else b f
  have hs := sum_replace d v i univ (mem_univ i) (fun j hj => by simp [v, d, hj])
  have hi : v i = repairRank (g i) (S i) (P.erase e) := by
    simp only [v, if_true, repairRank_insert (hall i)]
  have hle : v i ≤ d i := hi.le.trans (repairRank_mono (hall i) (S i) (erase_subset e P))
  have hp : ∑ j, d j ≤ ∑ f ∈ P, b f := h P
  change ∑ j, v j ≤ ∑ f ∈ P, t f
  by_cases hep : e ∈ P
  · have ht := sum_replace b t e P hep (fun f hf => by simp [t, hf])
    have hte : t e = b e - 1 := by simp [t]
    rcases hp.eq_or_lt with hq | hq
    · have : v i < d i := hi.trans_lt (hspend P hep hq)
      omega
    · omega
  · have ht : (∑ f ∈ P, t f) = ∑ f ∈ P, b f := by
      exact sum_congr rfl fun f hf => if_neg (fun hfe : f = e => hep (hfe ▸ hf))
    omega

theorem repair_pack (hall : ∀ i, Connected (g i) univ)
    (h : ∀ P, (∑ i, repairRank (g i) (S i) P) ≤ ∑ e ∈ P, b e) :
    ∃ F : I → Finset E, (∀ i, Connected (g i) (S i ∪ F i)) ∧
      ∀ e, (∑ i, if e ∈ F i then 1 else 0) ≤ b e := by
  classical
  induction hn : (∑ e, b e) using Nat.strong_induction_on generalizing b S with
  | h n ih =>
    by_cases hc : ∀ i, Connected (g i) (S i)
    · exact ⟨fun _ => ∅, by simpa using hc, fun _ => by simp⟩
    push_neg at hc
    obtain ⟨i₀, h₀⟩ := hc
    haveI : Nonempty I := ⟨i₀⟩
    have hpos : 0 < ∑ e, b e := by
      have hi : 0 < repairRank (g i₀) (S i₀) univ := by
        apply Nat.pos_of_ne_zero
        simpa [repairRank_eq_zero_iff (hall i₀)] using h₀
      exact hi.trans_le ((single_le_sum (f := fun j => repairRank (g j) (S j) univ)
        (fun j _ => Nat.zero_le _) (mem_univ i₀)).trans (h univ))
    obtain ⟨e, _, he⟩ := exists_lt_of_sum_lt
      (show (∑ _ : E, (0 : ℕ)) < ∑ e, b e by simpa using hpos)
    obtain ⟨i, hspend⟩ := repair_spend
      (fun j => repairRank_supermodular (hall j) (S j)) h he
    let U := fun j => if j = i then insert e (S j) else S j
    let t := fun f => if f = e then b f - 1 else b f
    have hlt : (∑ f, t f) < n := by
      have ht := sum_replace b t e univ (mem_univ _) (fun f hf => by simp [t, hf])
      have : t e = b e - 1 := by simp [t]
      omega
    obtain ⟨F, hF, huse⟩ := ih _ hlt (S := U) (b := t)
      (repair_decrease hall h i e he hspend) rfl
    let G := fun j => if j = i then insert e (F j) else F j
    refine ⟨G, ?_, ?_⟩
    · intro j
      have hj := hF j
      by_cases hij : j = i <;> simpa [U, G, hij] using hj
    intro f
    have hsum := sum_replace (fun j => if f ∈ F j then 1 else 0)
      (fun j => if f ∈ G j then 1 else 0) i univ (mem_univ _) (fun j hj => by simp [G, hj])
    have hh := huse f
    by_cases hfe : f = e
    · subst f
      simp only [G, if_true, mem_insert_self, t] at hsum hh ⊢
      omega
    · simp only [G, if_true, mem_insert, hfe, false_or, t, if_false] at hsum hh ⊢
      omega

#print axioms repair_pack

end
end RailBridge
