import BandPay
import BandLocal

/-!
# The cost of one response at each root state

For each root state use a sample of minimum total price.
The average for each triple of states gives a bound on the sum of its minima.
-/

namespace RailBridge.Paired.CycleBand
open Finset
noncomputable section

private theorem price_bound {z : Fin 4 → ℝ}
    (h : ∀ k, (∑ j, if j = k then 0 else z j) ≤ 0) : PriceBound z := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp +decide [Fin.sum_univ_four] at h0 h1 h2 h3
  refine ⟨by linarith,?_⟩
  intro i j hi hj hn
  apply or_iff_not_imp_left.mpr
  intro he
  fin_cases i <;> fin_cases j <;> first | contradiction | linarith!

private theorem minimum_rows (r : Fin 4 → Sample → Fin 4) (c : Fin 4 → Sample → ℝ)
    (hr : ∀ k (z : Fin 4 → ℝ), ∑ i, z (r k i) = 4 * ∑ j, if j = k then 0 else z j)
    (hc : ∀ k, (∑ i, c k i) ≤ 0) :
    ∃ t : Fin 4 → Fin 4 × Sample,
      (∀ j, r (t j).1 (t j).2 = j) ∧ PriceBound (fun j => c (t j).1 (t j).2) := by
  have hmin (j : Fin 4) : ∃ t : Fin 4 × Sample, r t.1 t.2 = j ∧
      ∀ k i, r k i = j → c t.1 t.2 ≤ c k i := by
    let k : Fin 4 := if j = 0 then 1 else 0
    have hne : j ≠ k := by unfold k; split <;> simp [*]
    let rows := univ.filter fun t : Fin 4 × Sample => r t.1 t.2 = j
    have hn : rows.Nonempty := by
      have hz := hr k (fun a => if j = a then 1 else 0)
      have hpos : (∑ i, if j = r k i then (1:ℝ) else 0) ≠ 0 := by
        rw [hz]
        have hi (a : Fin 4) : (if a = k then (0:ℝ) else if j = a then 1 else 0) =
            if j = a then 1 else 0 := by
          by_cases he : a = k
          · simp [he,hne]
          simp [he]
        simp [hi]
      obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hpos
      have hji : j = r k i := by by_contra hh; simp [hh] at hi
      exact ⟨(k,i),mem_filter.mpr ⟨mem_univ _,hji.symm⟩⟩
    obtain ⟨t,ht,hbest⟩ := exists_min_image rows (fun t => c t.1 t.2) hn
    exact ⟨t,(mem_filter.mp ht).2,fun a i ha =>
      hbest (a,i) (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
  choose t ht hh using hmin
  refine ⟨t,ht,price_bound ?_⟩
  intro k
  let z := fun j => c (t j).1 (t j).2
  have hle : (∑ i, z (r k i)) ≤ 0 :=
    (sum_le_sum fun i _ => hh _ k i rfl).trans (hc k)
  rw [hr] at hle
  exact nonpos_of_mul_nonpos_right hle (by norm_num)

variable {m : ℕ}

theorem state_prices (hm : 7 ≤ m)
    (X : Fin 4 → Sample → Edge m → Bool) (H : Fin 4 → Sample → Finset (Edge m))
    (hx : ∀ k s, Parity graph (X k s))
    (hh : ∀ k (w : Edge m → ℝ), ∑ s, ∑ e ∈ H k s, w e = ∑ e, w e)
    (hl : ∀ k (i : City m) (z : Fin 4 → ℝ),
        ∑ s, z (cutState (X k s ∘ ports i)) =
          4 * ∑ j, if j = (if i = 0 then k else 0) then 0 else z j)
    (w : Edge m → ℝ) (C : City m → (Edge m → Bool) → ℝ)
    (hC : ∀ i, StarPrice (star graph i) (C i)) (h0 : C 0 = (fun _ => 0)) :
    ∃ t : Fin 4 → Fin 4 × Sample,
      (∀ j, cutState (X (t j).1 (t j).2 ∘ ports 0) = j) ∧
      PriceBound (fun j => 12 * (∑ e ∈ H (t j).1 (t j).2, w e) +
        (∑ i, C i (X (t j).1 (t j).2)) - ∑ e, w e) := by
  let r := fun k s => cutState (X k s ∘ ports 0)
  let c := fun k s => 12 * (∑ e ∈ H k s, w e) + (∑ i, C i (X k s)) - ∑ e, w e
  apply minimum_rows r c
  · intro k z
    simpa only [r,if_true] using hl k 0 z
  intro k
  have hs (i : City m) : ∑ s, C i (X k s) ≤ 0 := by
    by_cases hi : i = 0
    · simp [hi,h0]
    obtain ⟨z,hz,hz'⟩ := (hC i).read (ports_inj hm i) (ports_star hm i)
    simp_rw [fun s => hz' _ (hx k s i)]
    rw [hl, if_neg hi]
    have h := hz.1
    simp +decide [Fin.sum_univ_four]
    linarith
  have ht : (∑ s, ∑ i, C i (X k s)) ≤ 0 := by
    rw [sum_comm]
    exact sum_nonpos fun i _ => hs i
  simp only [c,sum_sub_distrib,sum_add_distrib,← mul_sum,hh,sum_const,nsmul_eq_mul]
  have hn : (univ : Finset Sample).card = 12 := by decide
  rw [hn]
  push_cast
  linarith

#print axioms state_prices
end
end RailBridge.Paired.CycleBand
