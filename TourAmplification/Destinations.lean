import TourAmplification.ParityCost

/-!
# A common edge allowance for an arbitrary list of destinations

A prescribed multigraph can have any odd vertices. For each destination
allow extra traversals to obtain a walk from the root to that destination.
A cut needs exactly the probability of a change of parity there.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

variable {V E I : Type} [Fintype E] [Fintype I]
    {g : E → V × V} {t : I → V} {b : E → ℕ}
    {y w : E → ℝ} {p A : I → ℝ}

/-- Total probability of a destination with the wrong initial cut parity. -/
def demand (g : E → V × V) (b : E → ℕ) (r : I) (t : I → V) (p : I → ℝ)
    (f : V → Bool) : ℝ :=
  ∑ i, if crossing g b f % 2 = (if f (t r) = f (t i) then 0 else 1) then 0 else p i

private def hub (g : E → V × V) (t : I → V) : E ⊕ I → Option V × Option V :=
  Sum.elim (fun e => (some (g e).1, some (g e).2)) (fun i => (none, some (t i)))

private theorem hub_cross (m : E ⊕ I → ℕ) (f : Option V → Bool) :
    crossing (hub g t) m f =
      crossing g (m ∘ Sum.inl) (f ∘ some) +
      ∑ i, if f none = f (some (t i)) then 0 else m (.inr i) := by
  simp [crossing,hub,Fintype.sum_sum_type]

private theorem hub_odd (r : I) [DecidableEq I] (f : Option V → Bool)
    (h : Odd (crossing (hub g t)
      (Sum.elim b fun i => if i = r then 1 else 0) f)) :
    crossing g b (f ∘ some) % 2 = if f none = f (some (t r)) then 1 else 0 := by
  rw [hub_cross] at h
  rw [sum_eq_single r] at h
  · have hh : Odd (crossing g b (f ∘ some) +
        if f none = f (some (t r)) then 0 else 1) := by
      simpa only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,ite_true] using h
    rw [Nat.odd_iff] at hh
    split_ifs at hh ⊢ <;> omega
  · intro i _ hi
    simp [hi]
  simp

private theorem hub_cuts (r : I) [DecidableEq I] (hp : ∑ i, p i = 1)
    (hcut : ∀ f, demand g b r t p f ≤ mass g y f) (f : Option V → Bool)
    (h : Odd (crossing (hub g t)
      (Sum.elim b fun i => if i = r then 1 else 0) f)) :
    1 ≤ mass (hub g t) (Sum.elim y p) f := by
  have hd := hub_odd r f h
  have he : demand g b r t p (f ∘ some) +
      (∑ i, if f none = f (some (t i)) then 0 else p i) = 1 := by
    rw [demand,hd,← sum_add_distrib,← hp]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    have hz (a b c : Bool) (x : ℝ) :
        (if (if a = b then 1 else 0) = (if b = c then 0 else 1) then 0 else x) +
          (if a = c then 0 else x) = x := by
      cases a <;> cases b <;> cases c <;> simp
    exact hz (f none) (f (some (t r))) (f (some (t i))) (p i)
  rw [← he]
  refine (add_le_add_right (hcut (f ∘ some)) _).trans_eq ?_
  simp [mass,hub,Fintype.sum_sum_type]

private theorem hub_lower (m : E ⊕ I → ℕ) (r : I) [DecidableEq I]
    (he : ∀ f, Even (crossing (hub g t)
      (Sum.elim b (fun i => if i = r then 1 else 0) + m) f))
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ i, A i ≤ C / 2)
    (hw : ∀ e, 0 ≤ w e)
    (hl : ∀ i n, Ends g (b + n) (t r) (t i) 1 → A i ≤ price w n) :
    C ≤ price (Sum.elim w fun i => C - A i) m := by
  let q (i : I) := m (.inr i)
  have ho : Odd (∑ i, q i) := by
    have h := he (fun v => v.isSome)
    rw [crossing_plus,hub_cross,hub_cross] at h
    simp [crossing,Function.comp_def,sum_ite_eq',Nat.even_iff] at h
    rw [Nat.odd_iff]
    unfold q
    omega
  have hm : price (Sum.elim w fun i => C - A i) m =
      price w (m ∘ Sum.inl) + ∑ i, (C - A i) * q i := by
    simp [price,Fintype.sum_sum_type,q]
  rw [hm]
  by_cases h : ∑ i, q i = 1
  · obtain ⟨i,hi⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    have hi' : q i = 1 := by
      have := single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have hrest (j : I) (hj : j ≠ i) : q j = 0 := by
      have hpair := sum_le_sum_of_subset (subset_univ ({i,j} : Finset I)) (f := q)
      rw [sum_pair hj.symm] at hpair
      omega
    have hx : Ends g (b + m ∘ Sum.inl) (t r) (t i) 1 := by
      intro f
      let u : Option V → Bool := (Option.elim · false f)
      have hk := he u
      rw [crossing_plus,hub_cross,hub_cross,sum_eq_single r,
        sum_eq_single i] at hk
      · rw [crossing_plus]
        simp only [u,Function.comp_def,Option.elim_some,Option.elim_none,Sum.elim_inl,
          Sum.elim_inr,ite_true,Nat.even_iff,show m (.inr i) = 1 from hi'] at hk
        change (crossing g b f + (if false = f (t r) then 0 else 1) +
          (crossing g (m ∘ Sum.inl) f + if false = f (t i) then 0 else 1)) % 2 = 0 at hk
        cases hf : f (t r) <;> cases hi : f (t i) <;> simp [hf,hi] at hk ⊢ <;> omega
      · intro j _ hj
        simp [show m (.inr j) = 0 from hrest j hj]
      · simp
      · intro j _ hj
        simp [hj]
      simp
    rw [sum_eq_single i]
    · rw [hi',Nat.cast_one,mul_one]
      linarith [hl _ _ hx]
    · intro j _ hj
      simp [hrest j hj]
    simp
  have h2 : 2 ≤ (∑ i, (q i : ℝ)) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show 2 ≤ ∑ i, q i by have := ho.pos; omega)
  have h3 : C ≤ ∑ i, (C - A i) * q i := calc
    C = C / 2 * 2 := by ring
    _ ≤ C / 2 * (∑ i, (q i : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [ha i])
        (Nat.cast_nonneg _)
  exact h3.trans (le_add_of_nonneg_left
    (sum_nonneg fun i _ => mul_nonneg (hw _) (Nat.cast_nonneg _)))

/-- One cut inequality for each cut bounds the mean cost of extending
a given multigraph. Each destination can use its own extension. -/
theorem destination_bound [Fintype V] (r : I)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : ∀ e, 0 ≤ w e) (hy : ∀ e, 0 ≤ y e)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hcut : ∀ f, demand g b r t p f ≤ mass g y f)
    (hA : ∀ i n, Ends g (b + n) (t r) (t i) 1 → A i ≤ price w n) :
    ∑ i, p i * A i ≤ ∑ e, y e * w e := by
  classical
  let C := 2 * ∑ i, |A i|
  have hc : 0 ≤ C := mul_nonneg (by norm_num) (sum_nonneg fun i _ => abs_nonneg _)
  have ha (i : I) : A i ≤ C/2 := by
    have h := single_le_sum (f := fun j => |A j|) (fun j _ => abs_nonneg _) (mem_univ i)
    unfold C
    linarith [le_abs_self (A i)]
  let k := Sum.elim b (fun i => if i = r then 1 else 0)
  let c := Sum.elim w (fun i => C - A i)
  have hpos (e : E ⊕ I) : 0 ≤ c e := by
    rcases e with e|i
    · exact hw e
    change 0 ≤ C - A i
    linarith [ha i]
  have hn (e : E ⊕ I) : (hub g t e).1 ≠ (hub g t e).2 := by
    rcases e with e|i
    · simpa [hub] using hl e
    simp [hub]
  have hy' (e : E ⊕ I) : 0 ≤ Sum.elim y p e := by
    rcases e with e|i
    · exact hy e
    exact hp i
  obtain ⟨m,hm,hm'⟩ := even_extension (b := k) hn hpos hy' (hub_cuts r hs hcut)
  have hv := (hub_lower m r hm hc ha hw hA).trans hm'
  simp only [c,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sub,sum_sub_distrib,
    ← sum_mul,hs,one_mul] at hv
  linarith

#print axioms destination_bound

end
end TourAmplification
