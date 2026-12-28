import BalancedRegular
import RegularMatching

/-!
# Weight bound for a regular two-factor

A balanced orientation gives `h` two-factors of a `2 * h`-regular multigraph.
One of these two-factors has a weight that is not more than `1 / h` of the total weight.
-/

namespace RailBridge.Join

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {h : ℕ}

omit [Fintype E] [DecidableEq E] in
private theorem sum_of_unique {U : Finset E} {f : E → V}
    (hf : ∀ v, ∃! e, f e = v ∧ e ∈ U) (q : V → ℕ) :
    (∑ e ∈ U, q (f e)) = ∑ v, q v := by
  calc
    (∑ e ∈ U, q (f e)) = ∑ e ∈ U, ∑ v, if f e = v then q v else 0 := by
      apply sum_congr rfl
      intro e _
      simp
    _ = ∑ v, ∑ e ∈ U, if f e = v then q v else 0 := sum_comm
    _ = ∑ v, q v := by
      apply sum_congr rfl
      intro v _
      obtain ⟨e₀, ⟨hfe₀, he₀U⟩, hu⟩ := hf v
      rw [sum_eq_single e₀]
      · simp [hfe₀]
      · intro e heU hne
        simp [show f e ≠ v from fun h => hne (hu e ⟨h, heU⟩)]
      · intro h
        exact (h he₀U).elim

/-- The color classes partition the edges into spanning factors of degree two. -/
theorem factor_partition [Nonempty V] (hh : 0 < h)
    (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = (h + h) * ∑ v, q v)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → h + h ≤ boundary g f) :
    ∃ c : E → Fin h, ∀ i, ∀ q : V → ℕ,
      (∑ e ∈ univ.filter (fun e => c e = i), (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v := by
  obtain ⟨d, hs, hbal⟩ := regular_orientation hh hg hd hc
  have hdeg (v : V) :
      (univ.filter fun e => (d e).1 = v).card = h ∧
      (univ.filter fun e => (d e).2 = v).card = h := by
    have hv := hbal (fun x => if x = v then 1 else 0)
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, mul_one] at hv
    rw [card_filter, card_filter]
    exact hv
  obtain ⟨c, hcL, hcR⟩ := CutParityLaw.regular_coloring h
    (fun e => (d e).1) (fun e => (d e).2)
    (fun v => (hdeg v).1) (fun v => (hdeg v).2)
  let U : Fin h → Finset E := fun k => univ.filter fun e => c e = k
  refine ⟨c,fun k q => ?_⟩
  change (∑ e ∈ U k, (q (g e).1 + q (g e).2)) = _
  have hL : (∑ e ∈ U k, q (d e).1) = ∑ v, q v :=
    sum_of_unique (fun v => by simpa [U] using hcL v k) q
  have hR : (∑ e ∈ U k, q (d e).2) = ∑ v, q v :=
    sum_of_unique (fun v => by simpa [U] using hcR v k) q
  have hsum : (∑ e ∈ U k, (q (g e).1 + q (g e).2)) =
      (∑ e ∈ U k, q (d e).1) + ∑ e ∈ U k, q (d e).2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rcases hs e with he | he <;> simp [he, add_comm]
  rw [hsum, hL, hR, two_mul]

#print axioms factor_partition

/-- A `2 * h`-regular multigraph with `2 * h`-edge-connected cuts has a two-factor
with a weight that is not more than `1 / h` of the total weight. -/
theorem factor_price [Nonempty V] (hh : 0 < h)
    (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = (h + h) * ∑ v, q v)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → h + h ≤ boundary g f) (w : E → ℝ) :
    ∃ U : Finset E, (∀ q : V → ℕ, (∑ e ∈ U, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v) ∧
      (h : ℝ) * (∑ e ∈ U, w e) ≤ ∑ e, w e := by
  obtain ⟨c,hc'⟩ := factor_partition hh hg hd hc
  let U : Fin h → Finset E := fun k => univ.filter fun e => c e = k
  obtain ⟨k, _, hk⟩ := exists_min_image univ (fun k : Fin h => ∑ e ∈ U k, w e)
    ⟨⟨0, hh⟩, mem_univ _⟩
  refine ⟨U k, hc' k, ?_⟩
  calc
    (h : ℝ) * ∑ e ∈ U k, w e
        = ∑ _k' : Fin h, ∑ e ∈ U k, w e := by simp
    _ ≤ ∑ k' : Fin h, ∑ e ∈ U k', w e := sum_le_sum fun k' _ => hk k' (mem_univ k')
    _ = ∑ e, w e := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) w

#print axioms factor_price

end RailBridge.Join
