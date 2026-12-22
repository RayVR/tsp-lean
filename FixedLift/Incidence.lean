import FundamentalLift

/-!
# Fixed-denominator incidence expansions

Each city has `2 * d` incidence nodes. Two internal matchings give one
alternating circle. The external matching reverses each incidence copy.
-/

namespace FundamentalMatch
open Finset FractionalCuts TourHull
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One node for each incidence copy. -/
abbrev OneNode (m : V → V → ℕ) := Σ v : V, Port m v

/-- The initial city of an incidence copy. -/
def oneCity {m : V → V → ℕ} (p : OneNode m) : V := p.1

/-- The opposite incidence of the same edge copy. -/
def oneAcross {m : V → V → ℕ} (hsym : ∀ v w, m v w = m w v)
    (p : OneNode m) : OneNode m :=
  ⟨p.2.1, ⟨p.1, Fin.cast (hsym p.1 p.2.1) p.2.2⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem oneAcross_involutive {m : V → V → ℕ}
    (hsym : ∀ v w, m v w = m w v) :
    Function.Involutive (oneAcross hsym) := by
  intro p
  rcases p with ⟨v, w, i⟩
  change (⟨v, ⟨w, Fin.cast (hsym w v) (Fin.cast (hsym v w) i)⟩⟩ : OneNode m) =
    ⟨v, ⟨w, i⟩⟩
  have hi : Fin.cast (hsym w v) (Fin.cast (hsym v w) i) = i := by
    apply Fin.eq_of_val_eq
    rfl
  rw [hi]

omit [Fintype V] [DecidableEq V] in
theorem oneAcross_ne {m : V → V → ℕ}
    (hsym : ∀ v w, m v w = m w v) (hdiag : ∀ v, m v v = 0)
    (p : OneNode m) : oneAcross hsym p ≠ p := by
  intro heq
  have hc := congrArg Sigma.fst heq
  change p.2.1 = p.1 at hc
  rcases p with ⟨v, w, i⟩
  simp only at hc
  subst w
  rw [hdiag v] at i
  exact Fin.elim0 i

omit [Fintype V] [DecidableEq V] in
theorem oneAcross_matching {m : V → V → ℕ}
    (hsym : ∀ v w, m v w = m w v) (hdiag : ∀ v, m v v = 0) :
    IsMatching (oneAcross hsym) :=
  ⟨oneAcross_involutive hsym, oneAcross_ne hsym hdiag⟩

/-- Use the two internal matchings on pairs of labels.
An equivalence at each city converts its labels to incidence copies. -/
private theorem fixed_internal_start {m : V → V → ℕ} {d : ℕ}
    (hrow : ∀ v, ∑ w, m v w = 2 * d) :
    ∃ M H : OneNode m → OneNode m, IsMatching M ∧ IsMatching H ∧
      Internal oneCity M ∧ Internal oneCity H ∧ FiberConnected oneCity M H := by
  let t : V → V → ℕ := fun v w ↦ if v = w then d else 0
  let e : ∀ v, Port m v ≃ Port t v × Bool := fun v ↦
    Fintype.equivOfCardEq (by
      rw [card_port hrow v, Fintype.card_prod, Fintype.card_sigma]
      simp [t, Nat.mul_comm])
  let f : OneNode m ≃ Node t := Equiv.sigmaCongrRight e
  let pull := fun (M : Node t → Node t) (p : OneNode m) ↦ f.symm (M (f p))
  have hm (M : Node t → Node t) (h : IsMatching M) : IsMatching (pull M) := by
    constructor
    · intro p
      simp [pull, h.1 _]
    · intro p he
      exact h.2 (f p) (by simpa [pull] using congrArg f he)
  have hi (M : Node t → Node t) (h : Internal city M) : Internal oneCity (pull M) :=
    fun p => h (f p)
  obtain ⟨A, hA, hiA, h⟩ := exists_internal_start t
  refine ⟨_, _, hm _ hA, hm _ internalFlip_matching, hi _ hiA, hi _ internalFlip_internal, ?_⟩
  intro b ha hb p q hpq
  have inv (M : Node t → Node t) (h : Invariant (pull M) b) :
      Invariant M (b ∘ f.symm) := fun x => by simpa [pull] using h (f.symm x)
  have hv : city (f p) = city (f q) := hpq
  simpa using h _ (inv A ha) (inv internalFlip hb) (f p) (f q) hv

private theorem fixed_fiber_card {m : V → V → ℕ} {d : ℕ}
    (hrow : ∀ v, ∑ w, m v w = 2 * d) (v : V) :
    (univ.filter fun p : OneNode m => oneCity p = v).card = 2 * d := by
  rw [card_filter, Fintype.sum_sigma, sum_eq_single v]
  · simpa [oneCity] using card_port hrow v
  · intro w _ hw
    simp [oneCity, hw]
  · simp

omit [DecidableEq V] in
private theorem fixed_surjective {m : V → V → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hrow : ∀ v, ∑ w, m v w = 2 * d) :
    Function.Surjective (oneCity : OneNode m → V) := by
  intro v
  have hp : 0 < Fintype.card (Port m v) := by rw [card_port hrow v]; omega
  let p : Port m v := Classical.choice (Fintype.card_pos_iff.mp hp)
  exact ⟨⟨v, p⟩, rfl⟩

private theorem fixed_large_fiber {m : V → V → ℕ} {d : ℕ}
    (hd : 2 ≤ d) (hrow : ∀ v, ∑ w, m v w = 2 * d) (p q : OneNode m) :
    ∃ z, oneCity p = oneCity z ∧ z ≠ p ∧ z ≠ q := by
  let candidates := univ.filter fun z : OneNode m => oneCity z = oneCity p
  have hc : candidates.card = 2 * d := fixed_fiber_card hrow p.1
  have hpq := card_insert_le p ({q} : Finset (OneNode m))
  rw [card_singleton] at hpq
  have hlt : ({p, q} : Finset (OneNode m)).card < candidates.card := by omega
  obtain ⟨z, hzC, hzPair⟩ := exists_mem_not_mem_of_card_lt_card hlt
  refine ⟨z, (mem_filter.mp hzC).2.symm, ?_, ?_⟩
  · intro hzp
    subst z
    exact hzPair (by simp)
  · intro hzq
    subst z
    exact hzPair (by simp)

omit [DecidableEq V] in
theorem fixedAcross_objective {m : V → V → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hsym : ∀ v w, m v w = m w v) {x : V → V → ℝ}
    (hmx : ∀ v w, (m v w : ℝ) = d * x v w) (c : V → V → ℝ) :
    (1 / (d : ℝ)) *
        (∑ p : OneNode m, c (oneCity p) (oneCity (oneAcross hsym p))) / 2 =
      objective c x := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [oneCity, oneAcross]
  rw [Fintype.sum_sigma]
  simp only [Sigma.fst]
  have hport (v : V) :
      ∑ p : Port m v, c v p.1 = ∑ w, (m v w : ℝ) * c v w := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro w _
    simp only [Sigma.fst, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hport, hmx]
  unfold objective
  have heq : (∑ v, ∑ w, (d : ℝ) * x v w * c v w) =
      (d : ℝ) * ∑ v, ∑ w, c v w * x v w := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    ring
  rw [heq]
  field_simp [hdR]

omit [Fintype V] [DecidableEq V] in
theorem table_fixed_denominator {W : Type} [Fintype W] [DecidableEq W]
    {M H L : W → W} {d : ℕ} (hd : 1 ≤ d)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p)
    (hHL : ∀ p, H p ≠ L p) (p q : W) :
    ∃ k : ℕ, (d : ℝ) * table M H L (1 / (d : ℝ)) p q = k := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  by_cases hM : q = M p
  · subst q
    refine ⟨d, ?_⟩
    rw [table_M _ hMH hML]
    norm_num
  by_cases hH : q = H p
  · subst q
    refine ⟨d - 1, ?_⟩
    rw [table_H _ hMH hHL]
    field_simp [hdR]
  by_cases hL : q = L p
  · subst q
    refine ⟨1, ?_⟩
    rw [table_L _ hML hHL]
    field_simp [hdR]
  · refine ⟨0, ?_⟩
    rw [table_other _ hM hH hL]
    norm_num

/-- A fixed-denominator subtour point expands without a denominator increase. -/
theorem expand_fixed_point {d : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ Fintype.card V)
    (hx : SubtourFeasible x) {m : V → V → ℕ}
    (hmx : ∀ v w, (m v w : ℝ) = d * x v w) (r : V) :
    ∃ (R : OneNode m) (M H L : OneNode m → OneNode m),
      oneCity R = r ∧ Function.Surjective (oneCity : OneNode m → V) ∧
      3 ≤ Fintype.card (OneNode m) ∧
      IsMatching M ∧ IsMatching H ∧ IsMatching L ∧
      (∀ p, M p ≠ H p) ∧ (∀ p, M p ≠ L p) ∧ (∀ p, H p ≠ L p) ∧
      Internal oneCity M ∧ Internal oneCity H ∧
      (∀ p, oneCity (L p) ≠ oneCity p) ∧ FiberConnected oneCity M H ∧
      (fun p q => (if q = M p then 1 else 0) + if q = L p then 1 else 0) ∈ points R ∧
      (fun p q => (if q = H p then 1 else 0) + if q = L p then 1 else 0) ∈ points R ∧
      table M H L (1 / (d : ℝ)) ∈
        Set.extremePoints ℝ {y : OneNode m → OneNode m → ℝ | SubtourFeasible y} ∧
      (∀ p q, ∃ k : ℕ, (d : ℝ) * table M H L (1 / (d : ℝ)) p q = k) ∧
      (∀ c : V → V → ℝ, (∀ i, c i i = 0) →
        objective (fun p q => c (oneCity p) (oneCity q))
            (table M H L (1 / (d : ℝ))) = objective c x) ∧
      ∀ i, (univ.filter fun p : OneNode m => oneCity p = i).card = 2 * d := by
  have hsym (v w) : m v w = m w v := by
    apply Nat.cast_injective (R := ℝ)
    rw [hmx, hmx, hx.symm]
  have hdiag (v) : m v v = 0 := by
    apply Nat.cast_injective (R := ℝ)
    rw [hmx, hx.diag_zero, mul_zero, Nat.cast_zero]
  have hrow (v) : ∑ w, m v w = 2 * d := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum]
    simp only [hmx, ← mul_sum, hx.row_sum]
    push_cast
    ring
  let L := oneAcross hsym
  have hL : IsMatching L := oneAcross_matching hsym hdiag
  have he (p) : oneCity (L p) ≠ oneCity p := by
    rcases p with ⟨v, ⟨w, i⟩⟩
    change w ≠ v
    intro hwv
    subst w
    rw [hdiag v] at i
    exact Fin.elim0 i
  have hd1 : 1 ≤ d := hd.trans' (by norm_num)
  let a : ℝ := 1 / (d : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  have hp (c : V → V → ℝ) :
      a * (∑ p, c (oneCity p) (oneCity (L p))) / 2 = objective c x := by
    exact fixedAcross_objective hd1 hsym hmx c
  have hpi := fixed_surjective hd1 hrow
  obtain ⟨R, hR⟩ := hpi r
  have hcard := hn.trans (Fintype.card_le_of_surjective _ hpi)
  obtain ⟨M₀, H₀, hM₀, hH₀, hM₀i, hH₀i, hc₀⟩ := fixed_internal_start hrow
  obtain ⟨M, H, hM, hH, hMi, hHi, hc, _, hMLc, hHLc⟩ :=
    exists_two_joins oneCity L M₀ H₀ hL hM₀ hH₀ hM₀i hH₀i hc₀
      (base_connected hx hp)
  have hMH := internal_ne hM hH hc (fixed_large_fiber hd hrow)
  have hML (p) : M p ≠ L p := fun hEq => he p ((congrArg oneCity hEq).symm.trans (hMi p))
  have hHL (p) : H p ≠ L p := fun hEq => he p ((congrArg oneCity hEq).symm.trans (hHi p))
  refine ⟨R, M, H, L, hR, hpi, hcard, hM, hH, hL, hMH, hML, hHL,
    hMi, hHi, he, hc,
    matching_tour_point M L hM hL hcard hMLc R,
    matching_tour_point H L hH hL hcard hHLc R, ?_,
    table_fixed_denominator hd1 hMH hML hHL, ?_, fixed_fiber_card hrow⟩
  · exact extreme_lift hn hpi hM hH hL hMi hHi he hc ha ha' hx hp hMH hML hHL hHLc r
  · intro c hc
    exact objective_base hMi hHi hp c hc

#print axioms expand_fixed_point

end
end FundamentalMatch
