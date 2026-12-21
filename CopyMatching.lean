import CopyCut
import CopyScale

/-!
# T-joins as perfect matchings on vertex copies

The number of copies specifies the required parity at each vertex.
A cut through a group of copies has weight two or more.
If no group splits, the odd cut constraint on the vertices applies.
-/

namespace OddMatching

open Finset FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem whole_cut (m x : V → ℕ) (hx : ∀ i, x i = 0 ∨ x i = m i)
    (A z : V → V → ℝ) (hscale : ∀ i j, i ≠ j → (m i : ℝ) * m j * A i j = z i j) :
    ∃ U : Finset V, (∑ i ∈ U, m i) = (∑ i, x i) ∧
      cutWeight z U = ∑ i, ∑ j, (x i : ℝ) * ((m j : ℝ) - x j) * A i j := by
  let U := univ.filter fun i => x i ≠ 0
  have he (i : V) : x i = if i ∈ U then m i else 0 := by
    by_cases h : x i = 0
    · simp [U,h]
    · rw [if_pos (show i ∈ U by simp [U,h])]
      exact (hx i).resolve_left h
  refine ⟨U, ?_, ?_⟩
  · simp_rw [he, ← sum_filter]
    simp
  unfold cutWeight crossWeight
  simp_rw [he]
  calc
    _ = ∑ i, if i ∈ U then ∑ j, if j ∈ Uᶜ then z i j else 0 else 0 := by
      have hc : (univ.filter fun j => j ∈ Uᶜ) = Uᶜ := by ext; simp
      simp_rw [← sum_filter, hc]
      simp
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ U
      · rw [if_pos hi]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ U
        · simp [hj]
        · have hne : i ≠ j := by rintro rfl; contradiction
          simp [hi,hj,hscale i j hne]
      · simp [hi]

theorem copy_matching (z : V → V → ℝ) (hs : ∀ i j, z i j = z j i)
    (hd : ∀ i, z i i = 0) (hp : ∀ i j, 0 ≤ z i j)
    (m : V → ℕ) (hm : ∀ i, 2 ≤ m i) (hrow : ∀ i, (∑ j, z i j) ≤ 2 * m i)
    (hcut : ∀ U : Finset V, Odd (∑ i ∈ U, m i) → 2 ≤ cutWeight z U) :
    ∃ Y : (Σ v, Fin (m v)) → (Σ v, Fin (m v)) → ℝ, Point Y ∧
      ∀ c : V → V → ℝ, (∀ i, c i i = 0) →
        objective (fun p q => c p.1 q.1) Y = objective c z := by
  obtain ⟨A,hA,ha,hscale,hr⟩ := copy_scale z hs hd hp m hm hrow
  let Y (p q : Σ v, Fin (m v)) := if p = q then 0 else A p.1 q.1
  have ho (p q) (hne : p ≠ q) : Y p q = A p.1 q.1 := if_neg hne
  have hz (p) : Y p p = 0 := if_pos rfl
  refine ⟨Y, ⟨?_,hz,?_,?_,?_⟩,copy_value m A z hscale Y ho⟩
  · intro p q
    rcases eq_or_ne p q with rfl | h
    · rfl
    rw [ho _ _ h, ho _ _ (Ne.symm h), hA]
  · intro p q
    unfold Y
    split
    · exact le_rfl
    · exact ha _ _
  · intro p
    exact (copy_row m A Y ho hz p).trans (hr p.1)
  · intro S hS
    obtain ⟨x,hx,hcard,hweight⟩ := copy_cut m A Y ho S
    rw [hweight]
    by_cases hw : ∀ i, x i = 0 ∨ x i = m i
    · obtain ⟨U,hu,he⟩ := whole_cut m x hw A z hscale
      rw [← he]
      exact hcut U (by rwa [hu,hcard])
    push_neg at hw
    obtain ⟨v,hv,hv'⟩ := hw
    exact (hr v).symm.trans_le
      (split_copy m x hx A hA ha v (Nat.pos_of_ne_zero hv) (lt_of_le_of_ne (hx v) hv'))

#print axioms copy_matching

/-- Only terminals have an odd number of copies.
A nonterminal of weight four has exactly two copies. -/
theorem terminal_copies (z : V → V → ℝ) (S : Finset V) :
    ∃ m : V → ℕ, (∀ i, 2 ≤ m i) ∧ (∀ i, (∑ j, z i j) ≤ 2 * m i) ∧
      (∀ i ∉ S, (∑ j, z i j) = 4 → m i = 2) ∧
      (∀ f : V → ZMod 2, (∑ p : Σ v, Fin (m v), f p.1) = ∑ v ∈ S, f v) ∧
      ∀ U : Finset V, Odd (∑ v ∈ U, m v) ↔ Odd (U ∩ S).card := by
  let a := fun v => max 1 ⌈(∑ j, z v j) / 4⌉₊
  let m (v) := 2 * a v + if v ∈ S then 1 else 0
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold m a
    omega
  · intro i
    have he : 2 * ⌈(∑ j, z i j) / 4⌉₊ ≤ m i := by
      unfold m a
      omega
    have hr : (2 : ℝ) * ⌈(∑ j, z i j) / 4⌉₊ ≤ m i := by exact_mod_cast he
    linarith [Nat.le_ceil ((∑ j, z i j) / 4)]
  · intro i hi h
    norm_num [m, a, hi, h]
  · intro f
    rw [Fintype.sum_sigma, ← sum_filter_of_ne (s := univ) (p := fun v => v ∈ S)]
    · simp only [filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun v hv => ?_
      simp [m,hv,nsmul_eq_mul,show (2 : ZMod 2) = 0 by decide]
    · intro v _ hv
      by_contra h
      exact hv (by simp [m,h,nsmul_eq_mul,show (2 : ZMod 2) = 0 by decide])
  · intro U
    have h : (∑ v ∈ U, m v) = 2 * (∑ v ∈ U, a v) + (U ∩ S).card := by
      simp [m,sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter]
    rw [h, Nat.odd_iff, Nat.odd_iff]
    omega

#print axioms terminal_copies

end OddMatching
