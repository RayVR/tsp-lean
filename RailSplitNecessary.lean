import LineCore
import RailWalkBudget
import RailEndpoint

/-!
# Necessary split covers

A walk budget on long uniform rails projects to a split cover on the cap graph.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture RailBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}

private def reducedCount (m : ℕ) : ℕ :=
  if m = 0 then 0 else if Even m then 2 else 1

private theorem reducedCount_le_two (m : ℕ) : reducedCount m ≤ 2 := by
  by_cases hm : m = 0 <;> simp [reducedCount, hm]
  by_cases he : Even m <;> simp [reducedCount, hm, he]

private theorem reducedCount_le (m : ℕ) : reducedCount m ≤ m := by
  by_cases hm : m = 0
  · simp [reducedCount, hm]
  by_cases he : Even m
  · simp [reducedCount, hm, he]
    obtain ⟨t, ht⟩ := he
    omega
  · simp [reducedCount, hm, he]
    omega

private theorem reducedCount_pos_iff (m : ℕ) : 0 < reducedCount m ↔ 0 < m := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero]
  constructor
  · intro hred hm
    subst m
    exact hred rfl
  · intro hm
    by_cases he : Even m <;> simp [reducedCount, hm, he]

private theorem reducedCount_even_iff (m : ℕ) :
    Even (reducedCount m) ↔ Even m := by
  unfold reducedCount
  split
  next hm => simp [hm]
  next hm =>
    split
    next he => simp [he]
    next he =>
      constructor
      · intro h
        norm_num at h
      · exact fun h => (he h).elim

private theorem reduced_sum_even_iff {E : Type} [DecidableEq E]
    (S : Finset E) (a : E → ℕ) :
    Even (∑ e ∈ S, reducedCount (a e)) ↔ Even (∑ e ∈ S, a e) := by
  rw [Finset.even_sum_iff_even_card_odd, Finset.even_sum_iff_even_card_odd]
  have hf : {e ∈ S | Odd (reducedCount (a e))} = {e ∈ S | Odd (a e)} := by
    ext e
    simp only [mem_filter]
    simp only [← Nat.not_even_iff_odd, reducedCount_even_iff]
  rw [hf]

/-- Every long-rail walk budget projects to a split cover of the cap graph. -/
theorem split_cover_of_walk_budget (hn : 2 ≤ n) (hk : k < n)
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (hx : SubtourFeasible x) (hv : Value r R x) (hw : WalkBudget x k) :
    LineCore.SplitCover R k := by
  obtain ⟨f, hf, hc, hb⟩ := hw
  have hs (j u v) (h : 0 < f j u v) : 0 < x u v := by
    have hp := h.trans_le (single_le_sum (f := fun t => f t u v)
      (fun _ _ => Nat.zero_le _) (mem_univ j))
    have hpos : 0 < ((∑ t, f t u v : ℕ) : ℝ) := by exact_mod_cast hp
    exact pos_of_mul_pos_right (hpos.trans_le (hb u v)) (by positivity)
  let raw := fun j (p : I × Bool) => f j (tip n p) (tip n (R p))
  let cap := fun j p => reducedCount (raw j p)
  refine ⟨cap, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i
    obtain ⟨_, _, hd, hu, _⟩ := LineCore.split hR i
    rw [← hu, sum_union hd]
    let s : Fin n := ⟨0, by omega⟩
    have side_even (p : I × Bool) :
        Even ((∑ e ∈ LineCore.side R p, cap j e) +
          f j (p.1, s.castSucc) (p.1, s.succ)) := by
      have he := endpoint_side_even hn hR hsep hv hx (f j) (hf j) (hs j)
        (fun g hg => (hc j g hg).2) p s
      rw [Nat.even_add] at he ⊢
      rw [reduced_sum_even_iff]
      exact he
    have hfalse := side_even (i, false)
    have htrue := side_even (i, true)
    rw [Nat.even_add] at hfalse htrue ⊢
    exact hfalse.trans htrue.symm
  · intro i
    let a := fun j (s : Fin n) => f j (i, s.castSucc) (i, s.succ)
    have hm := omission_count hR hx hv f hf hs hc hb i
    have hrails (j) : ∀ s t, s ≠ t →
        2 ≤ a j s + a j t ∧ Even (a j s + a j t) := by
      have hall := interval_rail_cuts R
        (fun u s => f j (u, s.castSucc) (u, s.succ)) (by
          intro g hg hcap
          have he := hc j g hg
          unfold railCut at he
          rw [rail_cut_weight hn hv hx (f j) (hf j) (hs j) g hcap] at he
          exact he)
      exact hall i
    have hz (j s t) (hs0 : a j s = 0) (ht0 : a j t = 0) : s = t := by
      by_cases hst : s = t
      · exact hst
      · have hle := (hrails j s t hst).1
        omega
    obtain ⟨s, hspos⟩ := common_step hk (fun j => a j) hz hm
    have htotal : (∑ j, a j s) ≤ 4 * k := by
      have he := HalfCuts.subtour_edge_le_one (rail_card r hn) hx
        (show (i, s.castSucc) ≠ (i, s.succ) by simp [Fin.ext_iff])
      have hu := (hb (i, s.castSucc) (i, s.succ)).trans
        (mul_le_of_le_one_right (by positivity) he)
      exact_mod_cast hu
    have hlow (j) : 1 + (if Even (a j s) then 1 else 0) ≤ a j s := by
      have hp := hspos j
      split
      next he =>
        obtain ⟨t, ht⟩ := he
        omega
      next => omega
    have heven : (univ.filter fun j => Even (a j s)).card ≤ k := by
      have hh := (sum_le_sum (s := univ) fun j _ => hlow j).trans htotal
      rw [sum_add_distrib, ← card_filter, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hh
      omega
    have hodd : 2 * k ≤ (univ.filter fun j => Odd (a j s)).card := by
      have hpart : (univ.filter fun j => Even (a j s)).card +
          (univ.filter fun j => Odd (a j s)).card = 3 * k := by
        rw [card_filter, card_filter, ← sum_add_distrib]
        calc
          _ = ∑ _j : Fin (3 * k), (1 : ℕ) := by
            apply sum_congr rfl
            intro j _
            by_cases he : Even (a j s) <;>
              simp [← Nat.not_even_iff_odd, he]
          _ = _ := by simp
      omega
    have hfilter : (univ.filter fun j =>
        Odd (∑ e ∈ LineCore.side R (i, false), cap j e)) =
        univ.filter fun j => Odd (a j s) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      have he := endpoint_side_even hn hR hsep hv hx (f j) (hf j) (hs j)
        (fun g hg => (hc j g hg).2) (i, false) s
      rw [Nat.even_add] at he
      have hp : Even (∑ e ∈ LineCore.side R (i, false), cap j e) ↔
          Even (a j s) := by
        rw [reduced_sum_even_iff]
        exact he
      simpa only [← Nat.not_even_iff_odd] using not_congr hp
    rw [hfilter]
    exact hodd
  · intro j c hconst i q
    apply Classical.byContradiction
    intro hne
    let g : City I n → Bool := fun u => c u.1
    have hnc : PathSubtour.Nonconstant g := ⟨(i, 0), (q, 0), hne⟩
    have hcut := (hc j g hnc).1
    rw [raw_cut_weight hn hR hsep hv hx (f j) (hf j) (hs j)] at hcut
    have hline : (∑ u, ∑ s : Fin n,
        if g (u, s.castSucc) ≠ g (u, s.succ) then
          f j (u, s.castSucc) (u, s.succ) else 0) = 0 := by simp [g]
    have hcap : (∑ p, if g (tip n p) ≠ g (tip n (R p)) then
        f j (tip n p) (tip n (R p)) else 0) = 0 := by
      apply sum_eq_zero
      intro p _
      by_cases hcross : c p.1 ≠ c (R p).1
      · have hz : cap j p = 0 := Nat.eq_zero_of_not_pos fun hp' =>
          hcross (hconst p (mem_filter.mpr ⟨mem_univ _, hp'⟩))
        have hzraw : raw j p = 0 := by
          apply Nat.eq_zero_of_not_pos
          intro hrp
          exact (Nat.ne_of_gt ((reducedCount_pos_iff (raw j p)).2 hrp)) hz
        have hcrossg : g (tip n p) ≠ g (tip n (R p)) := by
          simpa [g] using hcross
        simp [hcrossg, raw, hzraw]
      · have hsameg : ¬ g (tip n p) ≠ g (tip n (R p)) := by
          simpa [g] using hcross
        simp [hsameg]
    rw [hline, hcap] at hcut
    omega
  · exact fun j p => reducedCount_le_two (raw j p)
  · intro p
    calc
      (∑ j, cap j p) ≤ ∑ j, raw j p :=
        sum_le_sum fun j _ => reducedCount_le (raw j p)
      _ ≤ 2 * k := by
        have h := hb (tip n p) (tip n (R p))
        rw [port_arc_half (show 1 ≤ n by omega) hx hv hR hsep p] at h
        have h' : ((∑ j, raw j p : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
          simp only [raw, Nat.cast_sum] at h ⊢
          norm_num [Nat.cast_mul] at h ⊢
          nlinarith
        exact_mod_cast h'

#print axioms split_cover_of_walk_budget

end

end RailBridge.Subdivision
