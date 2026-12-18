import SmallPerimeter
import MassPerimeter
import AdjustedDistance

/-!
# A charge on adjusted lengths

Let R be three times the gap minus the number of internal splits.
Each label contributes at most R / 2 to a triple.
A positive residual perimeter reduces this contribution.
The sum over the triples still pays for the entire residual.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- A numerical bound on the contribution from one vertex. -/
private theorem truncated_length (P R x : ℝ) (hP : 0 ≤ P) (hx : x ≤ P) :
    max x 0 - min (max x 0) (R/2) / 2 ≤ max (P/2) (P-R/4) := by
  have h := max_le hx hP
  rcases le_total (max x 0) (R/2) with ht | ht
  · rw [min_eq_left ht]
    linarith only [h,le_max_left (P/2) (P-R/4)]
  · rw [min_eq_right ht]
    linarith only [h,le_max_right (P/2) (P-R/4)]

omit [Fintype V] in
private theorem local_charge (k : ℕ) (L : Multiset (Finset V)) (q : V → ℕ)
    (s : V → ℝ) (f : V → V → ℕ)
    (hc : ∀ i j, (armError k q (lengthSum L) i j : ℝ) + lengthSum L i j + s i + s j =
      2 * k * (f i j : ℝ))
    (W B P R : ℝ) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hlo : ∀ i, -W ≤ s i) (hhi : ∀ i, s i ≤ P)
    (hB : ∀ i j, (lengthSum L i j : ℝ) + s i ≤ B)
    (h₁ : W + 2*R/3 ≤ k) (h₂ : B + R/3 ≤ 2*k)
    (h₃ : L.card + R/2 + 3*max (P/2) (P-R/4) ≤ 3*(k:ℝ)) (hsmall : R ≤ 6*k)
    (a b c : V) :
    let r := fun i => min (max (s i) 0) (R/2)
    R/6 * ((f a b:ℝ) + f a c + f b c) +
      (1 - ((f a b:ℝ) + f a c + f b c)/2) * (r a + r b + r c) ≤
        triError k q (lengthSum L) a b c := by
  intro r
  let F := f a b + f a c + f b c
  let T := r a + r b + r c
  have hr (i) : 0 ≤ r i := le_min (le_max_right _ _) (by linarith only [hR])
  have ht : 0 ≤ T := add_nonneg (add_nonneg (hr a) (hr b)) (hr c)
  obtain ⟨hzero,hone,htwo,hfull⟩ := price_perimeter k L q s f hc W B hlo hB a b c
  rw [← Nat.cast_add,← Nat.cast_add]
  change R/6 * (F:ℝ) + (1 - (F:ℝ)/2)*T ≤ _
  rcases (show F = 0 ∨ F = 1 ∨ F = 2 ∨ 3 ≤ F by omega) with h | h | h | h
  · have hle : T ≤ max (s a) 0 + max (s b) 0 + max (s c) 0 :=
      add_le_add (add_le_add (min_le_left _ _) (min_le_left _ _)) (min_le_left _ _)
    rw [h,Nat.cast_zero]
    simpa using hle.trans (hzero h)
  · have hle : T ≤ 2*(R/2) := (hone h).2 _
    rw [h,Nat.cast_one]
    linarith only [h₁,hle,(hone h).1]
  · rw [h,Nat.cast_ofNat]
    linarith only [h₂,htwo h]
  · have hF : (3:ℝ) ≤ (F:ℝ) := by exact_mod_cast h
    have hsum : max (s a) 0 + max (s b) 0 + max (s c) 0 - T/2 ≤
        3*max (P/2) (P-R/4) := by
      dsimp only [T,r]
      linarith only [truncated_length P R (s a) hP (hhi a),
        truncated_length P R (s b) hP (hhi b),truncated_length P R (s c) hP (hhi c)]
    have hx := mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hsmall)
    have hy := mul_nonneg (sub_nonneg.mpr hF) ht
    change (k:ℝ)*F - L.card - _ ≤ _ at hfull
    linear_combination hfull + hsum + h₃ + hx/6 + hy/2

/-- If the split and price bounds hold, the residual cannot have cost below two. -/
theorem perimeter_contradiction (hu : TripleWeights U) (k : ℕ)
    (L : Multiset (Finset V)) (q : V → ℕ) (s : V → ℝ) (f : V → V → ℕ)
    (hc : ∀ i j, (armError k q (lengthSum L) i j : ℝ) + lengthSum L i j + s i + s j =
      2 * k * (f i j : ℝ))
    (hf : objective (fun i j => (f i j : ℝ)) (used U) < 2)
    (W B P R : ℝ) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hlo : ∀ i, -W ≤ s i) (hhi : ∀ i, s i ≤ P)
    (hB : ∀ i j, (lengthSum L i j : ℝ) + s i ≤ B)
    (h₁ : W + 2*R/3 ≤ k) (h₂ : B + R/3 ≤ 2*k)
    (h₃ : L.card + R/2 + 3*max (P/2) (P-R/4) ≤ 3*(k:ℝ)) (hsmall : R < 6*k)
    (hcost : 3*k*(2-objective (fun i j => (f i j : ℝ)) (used U)) +
      weigh U (triError k q (lengthSum L)) ≤ R) : False := by
  let r := fun i => min (max (s i) 0) (R/2)
  have hr (i) : 0 ≤ r i := le_min (le_max_right _ _) (by linarith only [hR])
  have hmass := mass_perimeter hu f hf r hr (R/6) (triError k q (lengthSum L))
    (fun a b c _ _ _ => local_charge k L q s f hc W B P R hR hP hlo hhi hB
      h₁ h₂ h₃ hsmall.le a b c)
  have hdelta := mul_pos (sub_pos.mpr hsmall) (sub_pos.mpr hf)
  linarith only [hmass,hdelta,hcost]

#print axioms perimeter_contradiction

/-- The diameter and the error balance prevent a small gap at a common threshold. -/
theorem exclude_small_period (hu : TripleWeights U)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q p : V → ℕ)
    (hm : ∀ S ∈ L, large S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (u : ℕ) (hcap : ∀ a b, lengthSum L a b ≤ k+u) (f : V → V → ℕ)
    (hs : ∀ i j, f i j = f j i)
    (hf : objective (fun i j => (f i j : ℝ)) (used U) < 2)
    (R W : ℝ) (hW0 : 0 ≤ W) (hwidth : W ≤ u + R/4)
    (hmr : 4*(L.card:ℝ) + R = 6*k + 3*u)
    (hcrit : 25*((u:ℝ)+R) ≤ 21*k)
    (hcost : 3*k*(2-objective (fun i j => (f i j : ℝ)) (used U)) +
      weigh U (triError k q (lengthSum L)) + totalSpare U L = R) :
    let s := fun i => (q i:ℝ) - k*(p i:ℝ)
    (∀ i j, (armError k q (lengthSum L) i j : ℝ) + lengthSum L i j + s i + s j =
      2*k*(f i j:ℝ)) →
    (∀ i, -W ≤ s i ∧ s i ≤ W) → False := by
  intro s hc hW
  let E := weigh U (triError k q (lengthSum L))
  let S := totalSpare U L
  have hE : 0 ≤ E := error_nonneg hu _ _ _
  have hS : 0 ≤ S := totalSpare_nonneg hu L hm
  have hpay : 3*k*(2-objective (fun i j => (f i j : ℝ)) (used U)) + E + S = R := hcost
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hu' : (0:ℝ) ≤ u := Nat.cast_nonneg _
  have hsum : E + S < R := by
    linarith only [hpay,mul_pos hk' (sub_pos.mpr hf)]
  have hR : 0 < R := by linarith only [hE,hS,hsum]
  let P := min W R
  have hpw : P ≤ W := min_le_left _ _
  have hpr : P ≤ R := min_le_right _ _
  have hp : 0 ≤ P := le_min hW0 hR.le
  let B := (k:ℝ) + u + P
  have hB (i j) : (lengthSum L i j : ℝ) + s i ≤ B := by
    rcases le_total W R with hw | hw
    · have hh : (lengthSum L i j:ℝ) ≤ (k:ℝ) + u := by exact_mod_cast hcap i j
      dsimp only [B,P]
      rw [min_eq_left hw]
      exact add_le_add hh (hW i).2
    have hneg (v) : E + S < k + s v := by
      linarith only [hcrit,hwidth,hw,(hW v).1,hsum,hR]
    have h := adjusted_distance hu hk L q p hm hl he u hcap f hs hf hc hneg i j
    dsimp only [B,P]
    rw [min_eq_right hw]
    exact h.trans (add_le_add le_rfl hsum.le)
  have h₁ : W + 2*R/3 ≤ k := by linarith only [hcrit,hwidth,hR,hk']
  have h₂ : B + R/3 ≤ 2*k := by
    dsimp only [B]
    linarith only [hcrit,hwidth,hpr,hpw]
  have h₃ : L.card + R/2 + 3*max (P/2) (P-R/4) ≤ 3*(k:ℝ) := by
    rcases le_total (P/2) (P-R/4) with h | h
    · rw [max_eq_right h]
      linarith only [hcrit,hmr,hwidth,hpw,hpr,hk']
    · rw [max_eq_left h]
      linarith only [hcrit,hmr,hwidth,hpw,hpr,hk']
  have ht : ∀ i, s i ≤ P := by
    have hshort : W + 2*E/3 < k := by linarith only [h₁,hS,hsum]
    have hlong : B + E/3 < 2*k := by linarith only [h₂,hS,hsum]
    have hb := adjusted_leaf_cap hu L q s f hf hc W B (fun j => (hW j).1) hB hshort hlong
    intro i
    exact le_min (hW i).2 ((hb i).trans (show E ≤ R by linarith only [hS,hsum]))
  have hsmall : R < 6*k := by linarith only [hu',hk',hcrit]
  have hpaid : 3*k*(2-objective (fun i j => (f i j : ℝ)) (used U)) + E ≤ R := by
    linarith only [hpay,hS]
  exact perimeter_contradiction hu k L q s f hc hf W B P R hR.le hp
    (fun i => (hW i).1) ht hB h₁ h₂ h₃ hsmall hpaid

#print axioms exclude_small_period


end
end HalfCuts
