import LongCuts
import TerminalRatio

/-!
# Bipartite quotients from cut weights

Two cut-weight conditions on a partition give a bipartite block graph with `LongCuts`.
The first condition sets the cut weight of one union of parts to the part count plus one.
This cut makes each internal edge and each root pin cross.
The second condition gives the `LongCuts` bound for each nonconstant cut.
-/

namespace CutParityLaw

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- One cut attains the maximum weight. Each nonconstant cut satisfies the bound. -/
def BipartiteQuotient (x : V → V → ℝ) {T : Finset V} (P : Finpartition T) : Prop :=
  (∃ f : P.parts → Bool,
    cutWeight x ((selected P f).biUnion id) = (P.parts.card : ℝ) + 1) ∧
  ∀ z : P.parts → Bool, PathSubtour.Nonconstant z →
    6 ≤ cutWeight x ((selected P z).biUnion id) ∨
    ((univ.filter fun i : P.parts => z i = true).card : ℝ) <
      cutWeight x ((selected P z).biUnion id) ∨
    ((univ.filter fun i : P.parts => z i = false).card : ℝ) + 1 <
      cutWeight x ((selected P z).biUnion id)

/-- A `BipartiteQuotient` gives `LongCuts` and a map to two colors.
Each root pin has color `true`. Each internal edge has different colors at its ends. -/
theorem BipartiteQuotient.ports {T : Finset V} {P : Finpartition T}
    (h : BipartiteQuotient x P)
    {B : Type} [Fintype B]
    (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4))
    (hq : QuotientCuts x P u e)
    (hu : Function.Bijective (pinList u e)) :
    LongCuts (lower e) (Prod.fst ∘ u) ∧
      ∃ f : P.parts → Bool,
        (∀ j, f (u j).1 = true) ∧ ∀ b, f (e b).1.1 ≠ f (e b).2.1 := by
  obtain ⟨⟨f, hf⟩, hlong⟩ := h
  refine ⟨?_, f, ?_⟩
  · intro z hz
    have hqz := hq z
    rcases hlong z hz with h6 | htrue | hfalse
    · left
      have hreal : ((12 : ℕ) : ℝ) ≤ ((outlet (lower e) (Prod.fst ∘ u) z : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    · right
      left
      have hreal :
          ((2 * (univ.filter fun i : P.parts => z i = true).card : ℕ) : ℝ) <
            ((outlet (lower e) (Prod.fst ∘ u) z : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    · right
      right
      have hreal :
          ((2 * ((univ.filter fun i : P.parts => z i = false).card + 1) : ℕ) : ℝ) <
            ((outlet (lower e) (Prod.fst ∘ u) z : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
  · have hcard := Fintype.card_congr (Equiv.ofBijective (pinList u e) hu)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_coe] at hcard
    have hcount : Fintype.card B + 4 = 2 * P.parts.card + 2 := by omega
    have hout_real :
        ((outlet (lower e) (Prod.fst ∘ u) f : ℕ) : ℝ) = ((2 * P.parts.card + 2 : ℕ) : ℝ) := by
      rw [hq f, hf]
      push_cast
      ring
    have hout : outlet (lower e) (Prod.fst ∘ u) f = Fintype.card B + 4 := by
      have hout' : outlet (lower e) (Prod.fst ∘ u) f = 2 * P.parts.card + 2 := by
        exact_mod_cast hout_real
      omega
    have hcross_le : crossing (lower e) (fun _ => 1) f ≤ Fintype.card B := by
      calc
        crossing (lower e) (fun _ => 1) f
            = ∑ b : B, if f (e b).1.1 ≠ f (e b).2.1 then 1 else 0 := rfl
        _ ≤ ∑ _b : B, 1 := sum_le_sum fun b _ => by split_ifs <;> omega
        _ = Fintype.card B := by simp
    have hroot_le : (∑ j : Fin 4, (f (u j).1).toNat) ≤ 4 := by
      calc
        (∑ j : Fin 4, (f (u j).1).toNat)
            ≤ ∑ _j : Fin 4, 1 := sum_le_sum fun j _ => by cases f (u j).1 <;> decide
        _ = 4 := by simp
    unfold outlet at hout
    simp only [Function.comp_apply] at hout
    have hcross_eq : crossing (lower e) (fun _ => 1) f = Fintype.card B := by omega
    have hroot_eq : (∑ j : Fin 4, (f (u j).1).toNat) = 4 := by omega
    refine ⟨?_, ?_⟩
    · intro j
      have hsum : (∑ k : Fin 4, (f (u k).1).toNat) = ∑ _k : Fin 4, 1 := by
        simpa using hroot_eq
      have hle : ∀ k ∈ (univ : Finset (Fin 4)), (f (u k).1).toNat ≤ 1 :=
        fun k _ => by cases f (u k).1 <;> decide
      have h1 := (sum_eq_sum_iff_of_le hle).mp hsum j (mem_univ j)
      cases hj : f (u j).1 <;> simp_all
    · intro b
      have hsum : (∑ c : B, if f (e c).1.1 ≠ f (e c).2.1 then 1 else 0) = ∑ _c : B, 1 := by
        simpa [crossing, lower] using hcross_eq
      have hle : ∀ c ∈ (univ : Finset B),
          (if f (e c).1.1 ≠ f (e c).2.1 then 1 else 0) ≤ 1 :=
        fun c _ => by split_ifs <;> omega
      have h1 := (sum_eq_sum_iff_of_le hle).mp hsum b (mem_univ b)
      by_contra heq
      simp [heq] at h1

#print axioms BipartiteQuotient.ports

end
end CutParityLaw
