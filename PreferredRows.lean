import RowCapacity

/-!
# Reserve a family of rows together

Give each of n even rows mass 1/(3(n+r)). On a live edge with
t occurrences, the residual law must omit it r+t times per
2n+3r rows. Only the sums of these counts on odd cuts matter.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [DecidableEq E] {n r : ℕ} {A B : Finset E}
    {Y : Fin n → Finset E}

private theorem preferred_cut (he : ∀ i, Even (Y i ∩ B).card)
    (ha : ∀ i, Disjoint (Y i) A) :
    let t (e) := ∑ i, if e ∈ Y i then 1 else 0
    LocalParity (2*n+3*r) (fun e => if e ∈ A then 0 else 2*(n+r) - t e) B ↔
      (Odd (B \ A).card →
        2*n+3*r ≤ (B \ A).card * r + ∑ i, (Y i ∩ B).card) := by
  classical
  intro t
  let p (e) := if e ∈ A then 0 else 2*(n+r) - t e
  let c (e : E) (b : Bool) := if b then 2*n+3*r - p e else p e
  let d (e : E) := decide (e ∉ A)
  have ht (e) : t e ≤ n := by
    unfold t
    rw [← card_filter]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hd : (∑ e ∈ B, (d e).toNat) = (B \ A).card := by
    rw [sdiff_eq_filter,card_filter]
    exact sum_congr rfl fun e _ => by by_cases h : e ∈ A <;> simp [d,h]
  have htot : (∑ e ∈ B, c e (d e)) =
      (B \ A).card * r + ∑ i, (Y i ∩ B).card := by
    have hcost (e) : c e (d e) = (if e ∈ A then 0 else r) + t e := by
      by_cases h : e ∈ A
      · have hh (i) : e ∉ Y i := disjoint_right.mp (ha i) h
        simp [c,d,p,h,t,hh]
      simp [c,d,p,h]
      have := ht e
      omega
    simp only [hcost,sum_add_distrib,t]
    congr 1
    · rw [sdiff_eq_filter,← smul_eq_mul,← sum_const,sum_filter]
      simp only [ite_not]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
    simp
  constructor
  · intro h ho
    rw [← htot]
    exact h d (hd.symm ▸ ho)
  intro ho b hb
  change 2*n+3*r ≤ ∑ e ∈ B, c e (b e)
  have hm (e) : c e (d e) ≤ c e (b e) := by
    have := ht e
    by_cases h : e ∈ A <;> cases b e <;> simp [c,d,p,h]
    omega
  rcases Nat.even_or_odd (B \ A).card with hev|hod
  · obtain ⟨e,heB,hdiff⟩ : ∃ e ∈ B, d e ≠ b e := by
      apply Classical.byContradiction
      intro heq
      push_neg at heq
      rw [← hd,sum_congr rfl fun a ha => congrArg Bool.toNat (heq a ha)] at hev
      exact Nat.not_even_iff_odd.mpr hb hev
    have hrest := sum_le_sum (s := B.erase e) fun a _ => hm a
    rw [← add_sum_erase _ _ heB] at htot ⊢
    by_cases h : e ∈ A
    · have hh : b e = true := by simpa [d,h] using hdiff.symm
      simp [hh,c,p,h]
    have hh : b e = false := by simpa [d,h] using hdiff.symm
    have htwo : 2 ≤ (B \ A).card := by
      have := card_pos.mpr (show (B \ A).Nonempty from ⟨e,mem_sdiff.mpr ⟨heB,h⟩⟩)
      rw [Nat.even_iff] at hev
      omega
    have hnum : 2*t e ≤ ∑ i, (Y i ∩ B).card := by
      unfold t
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      split
      · next h' =>
        have := card_pos.mpr (show (Y i ∩ B).Nonempty from ⟨e,mem_inter.mpr ⟨h',heB⟩⟩)
        have := Nat.even_iff.mp (he i)
        omega
      simp
    have hlow : c e (d e) = r+t e := by
      have := ht e
      simp [c,p,d,h]
      omega
    rw [hlow] at htot
    rw [hh,show c e false = 2*(n+r)-t e by simp [c,p,h]]
    have := Nat.mul_le_mul_right r htwo
    omega
  rw [← htot] at ho
  exact (ho hod).trans (sum_le_sum fun e _ => hm e)


variable [Fintype V] [DecidableEq V] [Fintype E] {g : E → V × V}

/-- Prescribe one copy of each row in Y per 3(n+r) rows. Each live
edge must occur 2(n+r) times. The condition on odd cuts is exact
if the list can have a common multiple of these counts. -/
theorem preferred_rows_iff (hl : ∀ e, (g e).1 ≠ (g e).2)
    (he : ∀ i, EvenState g (Y i)) (ha : ∀ i, Disjoint (Y i) A) (hn : 0 < n+r) :
    (∀ U, Odd (border g U \ A).card →
      2*n+3*r ≤ (border g U \ A).card * r + ∑ i, (Y i ∩ border g U).card) ↔
    ∃ a : ℕ, 0 < a ∧ ∃ X : Fin ((2*n+3*r)*a) → Finset E,
      (∀ i, EvenState g (X i)) ∧ ∀ e, (∑ i, if e ∈ X i then 1 else 0) +
        a * (∑ i, if e ∈ Y i then 1 else 0) = a * (if e ∈ A then 0 else 2*(n+r)) := by
  let t (e) := ∑ i, if e ∈ Y i then 1 else 0
  let p (e) := if e ∈ A then 0 else 2*(n+r) - t e
  have hp (e) : p e ≤ 2*n+3*r := by unfold p; split <;> omega
  have heq (e a) : a * p e + a * t e = a * (if e ∈ A then 0 else 2*(n+r)) := by
    rw [← mul_add]
    by_cases h : e ∈ A
    · have hh (i) : e ∉ Y i := disjoint_right.mp (ha i) h
      simp [h,p,t,hh]
    have ht : t e ≤ n := by
      unfold t
      rw [← card_filter]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    simp [p,h,Nat.sub_add_cancel (show t e ≤ 2*(n+r) by omega)]
  constructor
  · intro hc
    have hloc (U) : LocalParity (2*n+3*r) p (border g U) :=
      (preferred_cut (fun i => even_inter_border (he i) U) ha).mpr (hc U)
    obtain ⟨a,ha',X,hx,hf⟩ := parity_cut_rates hl _ (by omega) _ hp (by
      intro f F hF
      let U := univ.filter (fun v => f v)
      have heq' : (univ.filter fun e => f (g e).1 ≠ f (g e).2) = border g U := by
        ext e
        cases h : f (g e).1 <;> cases h' : f (g e).2 <;> simp [U,border,h,h']
      apply LocalParity.cut _ hF
      rw [heq']
      exact hloc U)
    refine ⟨a,ha',X,hx,fun e => ?_⟩
    rw [hf]
    exact heq e a
  rintro ⟨a,ha',X,hx,hf⟩ U
  refine (preferred_cut (fun i => even_inter_border (he i) U) ha).mp ?_
  refine LocalParity.of_rows hp ha' X (fun i => even_inter_border (hx i) U) fun e => ?_
  exact Nat.add_right_cancel ((hf e).trans (heq e a).symm)

#print axioms preferred_rows_iff

/-- Append the prescribed copies to the other rows. The inequality
applies to all nonnegative functions at once, even for repeated rows. -/
theorem preferred_rows (hl : ∀ e, (g e).1 ≠ (g e).2)
    (he : ∀ i, EvenState g (Y i)) (ha : ∀ i, Disjoint (Y i) A) (hn : 0 < n+r)
    (hc : ∀ U, Odd (border g U \ A).card →
      2*n+3*r ≤ (border g U \ A).card * r + ∑ i, (Y i ∩ border g U).card) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E, (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ A then 0 else 2)) ∧
      ∀ f : Finset E → ℝ, (∀ S, 0 ≤ f S) →
        (∑ i, f (Y i)) / (3*((n:ℝ)+r)) ≤ (∑ i, f (X i)) / (3*q) := by
  obtain ⟨a,ha',X,hx,hf⟩ := (preferred_rows_iff hl he ha hn).mp hc
  let e : Fin (a*n) ≃ Fin a × Fin n := finProdFinEquiv.symm
  let T (i) := Y (e i).2
  have hT {R : Type} [AddCommMonoid R] (f : Finset E → R) :
      (∑ i, f (T i)) = a • ∑ i, f (Y i) := by
    rw [show (∑ i, f (T i)) = ∑ i : Fin a × Fin n, f (Y i.2) from
      e.sum_comp (fun i => f (Y i.2)),Fintype.sum_prod_type]
    simp
  refine ⟨a*(n+r),Nat.mul_pos ha' hn,?_⟩
  have hlen : 3 * (a*(n+r)) = a*n + (2*n+3*r)*a := by ring
  rw [hlen]
  refine ⟨Fin.append T X,?_,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact he _
    intro j
    rw [Fin.append_right]
    exact hx j
  · intro b
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    rw [hT (fun S => if b ∈ S then 1 else 0),smul_eq_mul,add_comm,hf]
    by_cases h : b ∈ A <;> simp [h]
    ring
  intro f hpos
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,hT f,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add]
  have h₁ : (0:ℝ) < a := by exact_mod_cast ha'
  have h₂ : (0:ℝ) < n+r := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := sum_nonneg (s := univ) (fun i _ => hpos (X i))
  linarith only [mul_nonneg this h₂.le]

#print axioms preferred_rows
end
end RailBridge.Paired
