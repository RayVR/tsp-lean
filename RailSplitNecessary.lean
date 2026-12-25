import ListPortBudget

/-!
# The parity quota for each rail

The port table gives a core cover with a weaker odd quota.
For length L, the decrease is at most 2⌊k/L⌋.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts LineCore

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
  {R : Equiv.Perm (I × Bool)}

/-- Preserve parity and positive support with at most two copies. -/
def reducedCount (m : ℕ) : ℕ :=
  if m = 0 then 0 else if Even m then 2 else 1

theorem reducedCount_le_two (m : ℕ) : reducedCount m ≤ 2 := by
  by_cases hm : m = 0 <;> simp [reducedCount, hm]
  by_cases he : Even m <;> simp [reducedCount, hm, he]

theorem reducedCount_le (m : ℕ) : reducedCount m ≤ m := by
  by_cases hm : m = 0
  · simp [reducedCount, hm]
  by_cases he : Even m
  · simp [reducedCount, hm, he]
    obtain ⟨t, ht⟩ := he
    omega
  · simp [reducedCount, hm, he]
    omega

theorem reducedCount_pos_iff (m : ℕ) : 0 < reducedCount m ↔ 0 < m := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero]
  constructor
  · intro hred hm
    subst m
    exact hred rfl
  · intro hm
    by_cases he : Even m <;> simp [reducedCount, hm, he]

theorem reducedCount_even_iff (m : ℕ) :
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

theorem reduced_sum_even_iff {E : Type} [DecidableEq E]
    (S : Finset E) (a : E → ℕ) :
    Even (∑ e ∈ S, reducedCount (a e)) ↔ Even (∑ e ∈ S, a e) := by
  rw [Finset.even_sum_iff_even_card_odd, Finset.even_sum_iff_even_card_odd]
  have hf : {e ∈ S | Odd (reducedCount (a e))} = {e ∈ S | Odd (a e)} := by
    ext e
    simp only [mem_filter]
    simp only [← Nat.not_even_iff_odd, reducedCount_even_iff]
  rw [hf]

private theorem parity_price_le {a s : ℕ} (h : Even (a + s)) :
    (if Odd s then 1 else 2) ≤ if a = 0 then 2 else a := by
  by_cases hs : Odd s
  · rw [if_pos hs]
    split
    next ha =>
      subst a
      have he : Even s := by simpa using h
      exact False.elim ((Nat.not_even_iff_odd.mpr hs) he)
    next ha => omega
  rw [if_neg hs]
  by_cases ha : a = 0
  · simp [ha]
  rw [if_neg ha]
  have hse : Even s := Nat.not_odd_iff_even.mp hs
  obtain ⟨q, hq⟩ := h
  obtain ⟨w, hw⟩ := hse
  omega

private theorem core_member (hR : ∀ p, p.1 ≠ (R p).1)
    (a : I → ℕ) (b : I × Bool → ℕ)
    (he : ∀ p, Even (a p.1 + b p + b (R.symm p)))
    (hc : ∀ g : I × Bool → Bool, (∀ i, 0 < a i → g (i,false) = g (i,true)) →
      (∀ p, 0 < b p → g p = g (R p)) → ∀ p q, g p = g q) :
    Connected (fun p : I × Bool => (p.1,(R p).1)) (univ.filter fun p => 0 < b p) ∧
    ∀ i, Even (∑ p ∈ incident R i, b p) ∧
      2 + 2 * (if a i = 0 then 1 else 0) ≤ ∑ p ∈ incident R i, b p := by
  have hcon : Connected (fun p : I × Bool => (p.1,(R p).1))
      (univ.filter fun p => 0 < b p) := by
    intro g hg p q
    exact hc (fun z => g z.1) (fun _ _ => rfl)
      (fun z hz => hg z (mem_filter.mpr ⟨mem_univ z,hz⟩)) (p,false) (q,false)
  refine ⟨hcon,fun i => ?_⟩
  obtain ⟨_,_,hd,hu,_⟩ := LineCore.split hR i
  have hside (v : Bool) :
      Even (a i + ∑ e ∈ side R (i,v), b e) := by
    simpa [side_sum_symm hR, add_assoc] using he (i,v)
  have heven : Even (∑ p ∈ incident R i, b p) := by
    rw [← hu,sum_union hd,Nat.even_add]
    exact (Nat.even_add.mp (hside false)).symm.trans (Nat.even_add.mp (hside true))
  refine ⟨heven,?_⟩
  split
  next ha =>
    rw [← hu,sum_union hd]
    have hmin (v : Bool) : 2 ≤ ∑ e ∈ side R (i,v), b e := by
      obtain ⟨w,hw⟩ := hside v
      by_contra hlt
      have hz : ∑ e ∈ side R (i,v), b e = 0 := by omega
      let g : I × Bool → Bool := fun p => decide (p = (i,v))
      have ha' (j : I) (hj : 0 < a j) : g (j,false) = g (j,true) := by
        have hne : j ≠ i := by rintro rfl; omega
        simp [g,hne]
      have hb' (p : I × Bool) (hp : 0 < b p) : g p = g (R p) := by
        have hne : p ∉ side R (i,v) := fun hm =>
          (not_lt_of_ge ((single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hm).trans
            hz.le)) hp
        rw [mem_side, not_or] at hne
        simp [g,hne.1,hne.2]
      have h := hc g ha' hb' (i,v) (R (i,v))
      have hne : R (i,v) ≠ (i,v) := fun h => hR (i,v) (congrArg Prod.fst h.symm)
      simp [g,hne] at h
    have hf := hmin false
    have ht := hmin true
    omega
  next =>
    obtain ⟨m,hm⟩ := heven
    by_contra hlt
    have hz : ∑ p ∈ incident R i, b p = 0 := by omega
    let g : I → Bool := fun j => decide (j = i)
    have hconst (p : I × Bool) (hp : p ∈ univ.filter fun p => 0 < b p) :
        g p.1 = g (R p).1 := by
      have hne : p ∉ incident R i := fun h =>
        (not_lt_of_ge ((single_le_sum (f := b) (fun _ _ => Nat.zero_le _) h).trans
          hz.le)) (mem_filter.mp hp).2
      simp only [incident, mem_filter, mem_univ, true_and, not_or] at hne
      simp [g,hne.1,hne.2]
    have h := hcon g hconst i (R (i,false)).1
    simp [g, (hR (i,false)).symm] at h

/-- For each path, at most k members omit a step.
A decrease of two in the quota implies L or more omissions. -/
theorem port_parity_bound {L : I → ℕ} (hR : ∀ p, p.1 ≠ (R p).1)
    {a : Fin (3 * k) → I → ℕ} {b : Fin (3 * k) → I × Bool → ℕ}
    (ha : ∀ i, ∃ t, L i * t ≤ (univ.filter fun j => a j i = 0).card ∧
      (∑ j, if a j i = 0 then 2 else a j i) ≤ 4 * k + 2 * t)
    (hb : ∀ p, (∑ j, b j p) ≤ 2 * k)
    (he : ∀ j p, Even (a j p.1 + b j p + b j (R.symm p)))
    (hc : ∀ j (g : I × Bool → Bool),
      (∀ i, 0 < a j i → g (i, false) = g (i, true)) →
      (∀ p, 0 < b j p → g p = g (R p)) → ∀ p q, g p = g q) :
    (∀ j i, Even (∑ p ∈ incident R i, b j p)) ∧
    (∀ j, Connected (fun p : I × Bool => (p.1,(R p).1))
      (univ.filter fun p => 0 < b j p)) ∧
    ∀ i, ∃ t, L i * t ≤ k ∧
      (∑ j, if Odd (∑ p ∈ side R (i,false), b j p) then 1 else 2) ≤ 4 * k + 2 * t := by
  have hm (j) := core_member hR (a j) (b j) (he j) (hc j)
  refine ⟨fun j i => ((hm j).2 i).1,fun j => (hm j).1,?_⟩
  intro i
  obtain ⟨t,ht,hf⟩ := ha i
  refine ⟨t,ht.trans ?_,le_trans (sum_le_sum fun j _ => ?_) hf⟩
  · have htot : (∑ j, ∑ p ∈ incident R i, b j p) ≤ 8 * k := by
      rw [sum_comm]
      have hcard := (LineCore.split hR i).2.2.2.2
      calc
        _ ≤ ∑ _p ∈ incident R i, 2 * k := sum_le_sum fun p _ => hb p
        _ = _ := by rw [sum_const,hcard,smul_eq_mul]; ring
    have hbnd := (sum_le_sum (s := univ) fun j _ => ((hm j).2 i).2).trans htot
    rw [sum_add_distrib, ← mul_sum, ← card_filter, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul] at hbnd
    omega
  · have hs : Even (a j i + ∑ p ∈ side R (i,false), b j p) := by
      simpa [side_sum_symm hR,add_assoc] using he j (i,false)
    exact parity_price_le hs

/-- Keep the parity and support of every cap count. -/
theorem PortBudget.project {L : I → ℕ} (hR : ∀ p, p.1 ≠ (R p).1)
    (h : PortBudget L R k) :
    ∃ b : Fin (3 * k) → I × Bool → ℕ,
      (∀ j i, Even (∑ p ∈ incident R i, b j p)) ∧
      (∀ j, Connected (fun p : I × Bool => (p.1,(R p).1))
        (univ.filter fun p => 0 < b j p)) ∧
      (∀ j p, b j p ≤ 2) ∧ (∀ p, (∑ j, b j p) ≤ 2 * k) ∧
      ∀ i, ∃ t, L i * t ≤ k ∧
        (∑ j, if Odd (∑ p ∈ side R (i,false), b j p) then 1 else 2) ≤ 4 * k + 2 * t := by
  obtain ⟨a,b,ha,hb,he,hc⟩ := h
  obtain ⟨hd,hconn,hload⟩ := port_parity_bound hR ha hb he hc
  refine ⟨fun j p => reducedCount (b j p),?_,?_,?_,?_,?_⟩
  · exact fun j i => (reduced_sum_even_iff _ (b j)).mpr (hd j i)
  · simpa only [reducedCount_pos_iff] using hconn
  · exact fun j p => reducedCount_le_two (b j p)
  · exact fun p => (sum_le_sum fun j _ => reducedCount_le (b j p)).trans (hb p)
  simpa only [← Nat.not_even_iff_odd, reduced_sum_even_iff] using hload

/-- An odd side needs one traversal. An even side needs two. -/
theorem parity_load (f : Fin (3 * k) → ℕ) :
    (∑ j, if Odd (f j) then 1 else 2) +
      (univ.filter fun j => Odd (f j)).card = 6 * k := by
  rw [card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _j : Fin (3 * k), 2 := by
      apply sum_congr rfl
      intro j _
      by_cases h : Odd (f j) <;> simp [h]
    _ = 6 * k := by simp; omega

/-- Each long path imposes its full quota. Short paths keep a weaker quota. -/
theorem PortBudget.odd_quota {L : I → ℕ} (hR : ∀ p, p.1 ≠ (R p).1)
    (hL : ∀ i, 1 ≤ L i) (h : PortBudget L R k) :
    ∃ b : Fin (3 * k) → I × Bool → ℕ,
      (∀ j i, Even (∑ p ∈ incident R i, b j p)) ∧
      (∀ i, 2 * k ≤ (univ.filter fun j => Odd (∑ p ∈ side R (i,false), b j p)).card +
        2 * (k / L i)) ∧
      (∀ j, Connected (fun p : I × Bool => (p.1,(R p).1))
        (univ.filter fun p => 0 < b j p)) ∧
      (∀ j p, b j p ≤ 2) ∧ (∀ p, (∑ j, b j p) ≤ 2 * k) := by
  obtain ⟨b,he,hc,hb,hs,ht⟩ := h.project hR
  refine ⟨b,he,fun i => ?_,hc,hb,hs⟩
  obtain ⟨t,hlim,hfull⟩ := ht i
  have hle : t ≤ k / L i := (Nat.le_div_iff_mul_le (hL i)).mpr (by rwa [mul_comm])
  have hp := parity_load (fun j => ∑ p ∈ side R (i,false), b j p)
  omega

theorem PortBudget.split_of_long {L : I → ℕ} (hR : ∀ p, p.1 ≠ (R p).1)
    (hL : ∀ i, k < L i) (h : PortBudget L R k) : SplitCover R k := by
  obtain ⟨b,he,ho,hc,hb,hs⟩ := h.odd_quota hR (fun i => by have := hL i; omega)
  exact ⟨b,he,fun i => by simpa [Nat.div_eq_of_lt (hL i)] using ho i,hc,hb,hs⟩

#print axioms PortBudget.odd_quota
#print axioms PortBudget.split_of_long

end

end RailBridge.Subdivision
