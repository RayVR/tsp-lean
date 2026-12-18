import CutObjectives
import Mathlib.Data.Int.Bitwise

/-!
# Integer detour normalization

Vertex prices convert an integer cost table to a parity metric.
-/

namespace FractionalCuts

open Finset

/-- Multiply the edge cost by two and subtract the two endpoint prices. -/
def detourPrice {V : Type} [DecidableEq V]
    (c : V → V → ℤ) (p : V → ℤ) (a b : V) : ℕ :=
  if a = b then 0 else (2 * c a b - p a - p b).toNat

private theorem detour_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (c : V → V → ℤ)
    (hc : ∀ a b, c a b = c b a) (p : V → ℤ)
    (hp : ∀ i j l, i ≠ j → i ≠ l → p i ≤ c i j + c i l - c j l)
    {a b : V} (hab : a ≠ b) :
    0 ≤ 2 * c a b - p a - p b := by
  have herase : 1 < (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  obtain ⟨l, hl, hlb⟩ := Finset.exists_mem_ne herase b
  have hla : l ≠ a := Finset.ne_of_mem_erase hl
  have hpa := hp a b l hab hla.symm
  have hpb := hp b a l hab.symm hlb.symm
  rw [hc b a] at hpb
  omega

private theorem detourPrice_coe {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (c : V → V → ℤ)
    (hc : ∀ a b, c a b = c b a) (p : V → ℤ)
    (hp : ∀ i j l, i ≠ j → i ≠ l → p i ≤ c i j + c i l - c j l)
    {a b : V} (hab : a ≠ b) :
    (detourPrice c p a b : ℤ) = 2 * c a b - p a - p b := by
  rw [detourPrice, if_neg hab]
  exact Int.toNat_of_nonneg (detour_nonneg hn c hc p hp hab)

/-- Detour normalization gives a symmetric metric with a two-color parity phase. -/
theorem detour_metric {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (c : V → V → ℤ)
    (hc : ∀ a b, c a b = c b a) (p : V → ℤ)
    (hp : ∀ i j l, i ≠ j → i ≠ l → p i ≤ c i j + c i l - c j l) :
    let d := detourPrice c p
    (∀ a b, d a b = d b a) ∧
      (∀ a, d a a = 0) ∧
      (∀ a b z, d a z ≤ d a b + d b z) ∧
      ∃ phase : V → Bool, ∀ a b,
        d a b % 2 = if phase a = phase b then 0 else 1 := by
  dsimp only
  have hsymm : ∀ a b, detourPrice c p a b = detourPrice c p b a := by
    intro a b
    unfold detourPrice
    by_cases hab : a = b
    · subst b
      simp
    · rw [if_neg hab, if_neg (Ne.symm hab), hc b a]
      congr 1
      ring
  have hdiag : ∀ a, detourPrice c p a a = 0 := by
    intro a
    simp [detourPrice]
  have htri : ∀ a b z,
      detourPrice c p a z ≤ detourPrice c p a b + detourPrice c p b z := by
    intro a b z
    by_cases haz : a = z
    · subst z
      simp [hdiag]
    by_cases hab : a = b
    · subst b
      simp [hdiag]
    by_cases hbz : b = z
    · subst z
      simp [hdiag]
    have hac := detourPrice_coe hn c hc p hp haz
    have hab' := detourPrice_coe hn c hc p hp hab
    have hbc := detourPrice_coe hn c hc p hp hbz
    have hpb := hp b a z (Ne.symm hab) hbz
    rw [hc b a] at hpb
    exact_mod_cast (show
      (detourPrice c p a z : ℤ) ≤
        (detourPrice c p a b : ℤ) + detourPrice c p b z by
      omega)
  refine ⟨hsymm, hdiag, htri, ⟨fun a ↦ decide (p a % 2 = 0), ?_⟩⟩
  intro a b
  by_cases hab : a = b
  · subst b
    simp [hdiag]
  have hd := detourPrice_coe hn c hc p hp hab
  have hmod : ((detourPrice c p a b % 2 : ℕ) : ℤ) =
      (2 * c a b - p a - p b) % 2 := by
    rw [Int.natCast_mod, hd]
    norm_num
  rcases Int.emod_two_eq_zero_or_one (p a) with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one (p b) with hb | hb <;>
    simp [ha, hb] <;> omega

/-- Detour normalization removes the vertex prices from each subtour objective. -/
theorem detour_value {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (c : V → V → ℤ)
    (hc : ∀ a b, c a b = c b a) (p : V → ℤ)
    (hp : ∀ i j l, i ≠ j → i ≠ l → p i ≤ c i j + c i l - c j l)
    {x : V → V → ℝ} (hx : SubtourFeasible x) :
    objective (fun a b ↦ (detourPrice c p a b : ℝ)) x =
      2 * (objective (fun a b ↦ (c a b : ℝ)) x - ∑ a, (p a : ℝ)) := by
  have hcost : objective (fun a b ↦ (detourPrice c p a b : ℝ)) x =
      objective (fun a b ↦
        2 * (c a b : ℝ) + (-1) * ((p a : ℝ) + (p b : ℝ))) x := by
    unfold objective
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : a = b
    · subst b
      simp [detourPrice, hx.diag_zero]
    · have hd := detourPrice_coe hn c hc p hp hab
      have hdreal : (detourPrice c p a b : ℝ) =
          2 * (c a b : ℝ) - (p a : ℝ) - (p b : ℝ) := by
        exact_mod_cast hd
      change (detourPrice c p a b : ℝ) * x a b =
        (2 * (c a b : ℝ) + (-1) * ((p a : ℝ) + (p b : ℝ))) * x a b
      rw [hdreal]
      ring
  rw [hcost, CutObjectives.objective_add,
    CutObjectives.objective_mul, CutObjectives.objective_mul,
    CutObjectives.objective_potential hx.symm hx.row_sum]
  ring

/-- Each vertex has a maximum integer price which satisfies all detour bounds. -/
theorem exists_greatest_detour_price {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (c : V → V → ℤ) (a : V) :
    ∃ q : ℤ,
      (∀ j l, a ≠ j → a ≠ l → q ≤ c a j + c a l - c j l) ∧
      ∀ z : ℤ, (∀ j l, a ≠ j → a ≠ l →
        z ≤ c a j + c a l - c j l) → z ≤ q := by
  let P := (Finset.univ.erase a).product (Finset.univ.erase a)
  let values := P.image fun e ↦ c a e.1 + c a e.2 - c e.1 e.2
  have herase : (Finset.univ.erase a).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hcard : (Finset.univ.erase a).card = 0 := by rw [h]; rfl
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at hcard
    omega
  have hP : P.Nonempty := herase.product herase
  have hvalues : values.Nonempty := hP.image _
  let q := values.min' hvalues
  refine ⟨q, ?_, ?_⟩
  · intro j l haj hal
    apply Finset.min'_le
    apply Finset.mem_image.mpr
    exact ⟨(j, l), Finset.mem_product.mpr
      ⟨by simp [Ne.symm haj], by simp [Ne.symm hal]⟩, rfl⟩
  · intro z hz
    have hqmem := Finset.min'_mem values hvalues
    obtain ⟨e, heP, heq⟩ := Finset.mem_image.mp hqmem
    have he := Finset.mem_product.mp heP
    have hea : e.1 ≠ a := Finset.ne_of_mem_erase he.1
    have he'a : e.2 ≠ a := Finset.ne_of_mem_erase he.2
    change z ≤ values.min' hvalues
    rw [← heq]
    exact hz e.1 e.2 hea.symm he'a.symm

#print axioms detour_metric
#print axioms detour_value
#print axioms exists_greatest_detour_price

end FractionalCuts
