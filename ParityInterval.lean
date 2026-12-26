import Prescribed.SmallCuts
import EvenComponents

/-!
# The middle third of the parity polytope

In a graph without bridges, prescribe the vertices of odd degree.
Edge frequencies from one third to two thirds need only the parity
tests on empty cuts and on pairs of edges.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {X : Finset E}

omit [DecidableEq E] [Fintype V] in
private theorem border_size (g : E → V × V) (U : Finset V) :
    (border g U).card = boundary g (fun v => decide (v ∈ U)) := by
  simp only [border,card_filter,boundary,jump,ite_not,decide_eq_decide]

omit [Fintype V] in
private theorem on_border (g : E → V × V) (U : Finset V) (X : Finset E) :
    (∑ e ∈ X, ((if (g e).1 ∈ U then 1 else 0 : ZMod 2) +
        (if (g e).2 ∈ U then 1 else 0))) =
      ∑ e ∈ border g U, if e ∈ X then 1 else 0 := by
  rw [sum_ite_mem,inter_comm,← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (g e).1 ∈ U <;> by_cases k : (g e).2 ∈ U <;> simp [border,h,k]
  decide

omit [Fintype V] in
private theorem count_on_cut
    (hX : ∀ f : V → ZMod 2, (∑ e ∈ X, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v)
    (U : Finset V) :
    (∑ e ∈ border g U, if e ∈ X then (1 : ZMod 2) else 0) = ((U ∩ S).card : ZMod 2) := by
  rw [← on_border]
  simpa only [sum_boole,filter_mem_eq_inter,inter_comm] using hX (fun v => if v ∈ U then 1 else 0)

omit [Fintype V] in
private theorem on_pair {e j : E} {U : Finset V} (hne : e ≠ j)
    (h : border g U = {e,j})
    (hX : ∀ f : V → ZMod 2, (∑ a ∈ X, (f (g a).1 + f (g a).2)) = ∑ v ∈ S, f v) :
    Even (U ∩ S).card ↔ (e ∈ X ↔ j ∈ X) := by
  rw [← ZMod.eq_zero_iff_even, ← count_on_cut hX, h, sum_pair hne]
  by_cases he : e ∈ X <;> by_cases hj : j ∈ X <;> simp [he,hj]
  decide

private theorem start_set (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hb : ∀ U, (border g U).card ≠ 1)
    (h₀ : ∀ U, border g U = ∅ → Even (U ∩ S).card) :
    ∃ X : Finset E, ∀ f : V → ZMod 2,
      (∑ e ∈ X, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v := by
  let G (p : E × Bool) := g p.1
  have cuts (U : Finset V) (ho : Odd (U ∩ S).card) :
      3 ≤ boundary G (fun v => decide (v ∈ U)) := by
    have hw := hb U
    have hn : border g U ≠ ∅ := fun he => (Nat.not_even_iff_odd.mpr ho) (h₀ U he)
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    rw [border_size] at hp hw
    simp only [boundary,G,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
    simp only [boundary] at hp hw
    omega
  obtain ⟨A,hA,_⟩ := third_edge_set (g := G) (fun p => hl p.1) S cuts (fun _ => 0) (by simp)
  obtain ⟨X,_,hX⟩ := keep_odd (fun p : A => p.val.1) (fun _ => 0) (by simp)
  refine ⟨X,fun f => ?_⟩
  rw [hX (fun e => f (g e).1 + f (g e).2),← hA]
  exact sum_coe_sort A (fun p => f (G p).1 + f (G p).2)

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem combine_lists {n : ℕ} (B : Fin n → E → ℕ)
    (hB : ∀ i, ∃ q : ℕ, 0 < q ∧ ∃ D : Fin (3*q) → Finset E,
      (∀ j, ∀ f : V → ZMod 2, (∑ e ∈ D j, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      ∀ e, (∑ j, if e ∈ D j then 1 else 0) = q * B i e) :
    ∃ q : ℕ, 0 < q ∧ ∃ D : Fin (3*n*q) → Finset E,
      (∀ j, ∀ f : V → ZMod 2, (∑ e ∈ D j, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      ∀ e, (∑ j, if e ∈ D j then 1 else 0) = q * ∑ i, B i e := by
  choose q hq D hp hc using hB
  let Q := ∏ i, q i
  have hQ : 0 < Q := prod_pos (fun i _ => hq i)
  have hd (i) : q i ∣ Q := dvd_prod_of_mem q (mem_univ i)
  choose r hr using hd
  let t (i) : Fin (3 * Q) ≃ Fin (3 * q i) × Fin (r i) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_prod]; rw [hr i,mul_assoc])
  let d (i : Fin n) (j : Fin (3 * Q)) := D i (t i j).1
  have h (i e) : (∑ j, if e ∈ d i j then 1 else 0) = Q * B i e := by
    rw [Equiv.sum_comp (t i) (fun z => if e ∈ D i z.1 then 1 else 0)]
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [hc,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [hr i]
    ring
  let z : Fin (3*n*Q) ≃ Fin n × Fin (3*Q) := Fintype.equivOfCardEq (by simp; ring)
  refine ⟨Q,hQ,fun j => d (z j).1 (z j).2,fun j => hp _ _,fun e => ?_⟩
  rw [Equiv.sum_comp z (fun p => if e ∈ d p.1 p.2 then 1 else 0)]
  simp only [Fintype.sum_prod_type,h,mul_sum]

private def threshold (n b : ℕ) (r : Prop) [Decidable r] (i : ℕ) : ℕ :=
  if r then (if i < b - n then 2 else 1)
  else (if i < 2*n - b then 1 else 2)

private theorem total_threshold {n b : ℕ} (hb : n ≤ b ∧ b ≤ 2*n)
    (r : Prop) [Decidable r] :
    (∑ i : Fin n, threshold n b r i.val) = b := by
  rw [Fin.sum_univ_eq_sum_range (threshold n b r)]
  have hh {a : ℕ} (ha : a ≤ n) : (∑ i ∈ range n, if i < a then 1 else 0) = a := by
    have ee : (range n).filter (· < a) = range a := by ext i; simp; omega
    rw [sum_boole,ee,card_range,Nat.cast_id]
  by_cases hr : r
  · have ht (i) : threshold n b r i = 1 + (if i < b - n then 1 else 0) := by
      simp [threshold,hr]; split <;> decide
    simp_rw [ht]
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,hh (by omega)]
    omega
  · have ht (i) : threshold n b r i + (if i < 2*n - b then 1 else 0) = 2 := by
      simp [threshold,hr]; split <;> decide
    have := sum_congr (s₁ := range n) rfl (fun i _ => ht i)
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,hh (by omega)] at this
    omega

private theorem pair_threshold {n b c : ℕ} (h : b + c = 3*n)
    (hb : n ≤ b ∧ b ≤ 2*n) (hc : n ≤ c ∧ c ≤ 2*n)
    {u v : Prop} [Decidable u] [Decidable v] (hv : ¬ (u ↔ v)) (i : ℕ) :
    ¬ (threshold n b u i = 2 ↔ threshold n c v i = 2) := by
  by_cases hu : u
  · have hh : ¬ v := fun h => hv (iff_of_true hu h)
    simp [threshold,hu,hh,show 2*n-c = b-n by omega]
    omega
  · have hh : v := by tauto
    simp [threshold,hu,hh,show 2*n-b = c-n by omega]
    omega

private theorem marked_cuts {n : ℕ} {b : E → ℕ}
    (h₀ : ∀ U, border g U = ∅ → Even (U ∩ S).card)
    (hb : ∀ e, n ≤ b e ∧ b e ≤ 2*n)
    (hne : ∀ U, (border g U).card ≠ 1)
    (hc : ∀ U e j, e ≠ j → border g U = {e,j} →
      if Even (U ∩ S).card then b e = b j else b e + b j = 3*n)
    (hX : ∀ f : V → ZMod 2, (∑ e ∈ X, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v)
    (i : ℕ) (f : V → Bool) (h : boundary g f ≤ 2) :
    (∑ e ∈ univ.filter (fun e => threshold n (b e) (e ∈ X) i = 2),
      ((f (g e).1).toNat + (f (g e).2).toNat : ZMod 2)) =
      ∑ v ∈ S, ((f v).toNat : ZMod 2) := by
  let U := univ.filter fun v => f v = true
  have he (v) : (↑(f v).toNat : ZMod 2) = if v ∈ U then 1 else 0 := by
    simp only [U,mem_filter,mem_univ,true_and]
    cases f v <;> decide
  have hF : (fun v => decide (v ∈ U)) = f := by ext v; simp [U]
  have hk : (border g U).card ≤ 2 := by rw [border_size,hF]; exact h
  simp_rw [he]
  rw [on_border]
  conv_rhs => rw [sum_boole,filter_mem_eq_inter,inter_comm S]
  by_cases hz : border g U = ∅
  · rw [hz,sum_empty,ZMod.eq_zero_iff_even.mpr (h₀ U hz)]
  have hne' := hne U
  obtain ⟨a,c,ha,hc'⟩ := card_eq_two.mp (show (border g U).card = 2 by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    omega)
  have hp := on_pair ha hc' hX
  specialize hc U a c ha hc'
  rw [← count_on_cut hX,hc',sum_pair ha,sum_pair ha]
  simp only [mem_filter,mem_univ,true_and]
  by_cases hpar : Even (U ∩ S).card
  · rw [if_pos hpar] at hc
    have heq := hp.mp hpar
    have hz (p : Prop) [Decidable p] :
        (if p then (1 : ZMod 2) else 0) + (if p then 1 else 0) = 0 := by split <;> decide
    by_cases ha' : a ∈ X
    · simp only [threshold,hc,ha',heq.mp ha',if_true,hz]
      decide
    · simp only [threshold,hc,ha',mt heq.mpr ha',if_false,hz]
      decide
  · rw [if_neg hpar] at hc
    have hdiff := mt hp.mpr hpar
    have ht := pair_threshold hc (hb a) (hb c) hdiff i
    split_ifs <;> first | decide | tauto

/-- Exact rational edge counts between one third and two thirds. Empty cuts need even
terminal parity. The two probabilities on a two-edge cut agree or sum to one,
according to that parity. These local tests suffice on a graph without bridges. -/
theorem parity_interval_iff (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hne : ∀ U, (border g U).card ≠ 1)
    (S : Finset V) {n : ℕ} (hn : 0 < n) (b : E → ℕ)
    (hb : ∀ e, n ≤ b e ∧ b e ≤ 2*n) :
    (∃ q : ℕ, 0 < q ∧ ∃ D : Fin (3*n*q) → Finset E,
      (∀ j, ∀ f : V → ZMod 2, (∑ e ∈ D j, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      ∀ e, (∑ j, if e ∈ D j then 1 else 0) = q * b e) ↔
    (∀ U, border g U = ∅ → Even (U ∩ S).card) ∧
    (∀ U e j, e ≠ j → border g U = {e,j} →
      if Even (U ∩ S).card then b e = b j else b e + b j = 3*n) := by
  constructor
  · rintro ⟨q,hq,D,hD,hc⟩
    constructor
    · intro U hU
      have hh := count_on_cut (hD ⟨0,by positivity⟩) U
      rw [hU,sum_empty] at hh
      exact ZMod.eq_zero_iff_even.mp hh.symm
    intro U a c ha he
    split
    next h =>
      apply Nat.eq_of_mul_eq_mul_left hq
      rw [← hc,← hc]
      exact sum_congr rfl fun j _ => if_congr ((on_pair ha he (hD j)).mp h) rfl rfl
    next h =>
      apply Nat.eq_of_mul_eq_mul_left hq
      rw [mul_add,← hc,← hc,← sum_add_distrib]
      have hh (j) : (if a ∈ D j then 1 else 0) + (if c ∈ D j then 1 else 0) = 1 := by
        have := mt (on_pair ha he (hD j)).mpr h
        split_ifs <;> first | decide | tauto
      simp_rw [hh]
      simp [mul_comm]
  rintro ⟨hz,hc⟩
  obtain ⟨X,hX⟩ := start_set hl hne hz
  let B (i : Fin n) (e : E) := threshold n (b e) (e ∈ X) i.val
  have hs : Even S.card := by simpa using hz univ (by simp [border])
  have hb' (f : V → Bool) : boundary g f ≠ 1 := by
    have h := hne (univ.filter fun v => f v = true)
    rw [border_size] at h
    simpa using h
  have hB (i e) : B i e = 1 ∨ B i e = 2 := by unfold B threshold; split_ifs <;> decide
  obtain ⟨q,hq,D,hD,hd⟩ := combine_lists (g := g) (S := S) B fun i =>
    parity_counts_small hl S hs (B i) (hB i) hb' (marked_cuts hz hb hne hc hX i.val)
  refine ⟨q,hq,D,hD,fun e => ?_⟩
  rw [hd]
  exact congrArg (q * ·) (total_threshold (hb e) (e ∈ X))

#print axioms parity_interval_iff

end
end RailBridge.Paired
