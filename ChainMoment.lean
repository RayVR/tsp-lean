import ChainComponents
import ChainCounts
import ChainEstimate
import ChainReindex

/-!
The moment of a valid partial matching depends on the lengths of its free chains.
A matching that closes a chain or joins two terminals has moment zero.
-/

namespace TerminalChains
open Finset OddConditioning ChainMass

variable {V : Type} [Fintype V] [DecidableEq V]
  {τ : V → V} {S : Finset (V × V)} {p : ℕ}

theorem Valid.counts (hτ : Function.Involutive τ) (hs : Valid τ S) :
    ∀ B ∈ parts τ S, (free S B).Nonempty ∧
      (free S B).card + (tips τ B).card = 2 ∧
      B.card = 2 * len B + (free S B).card := by
  intro B hB
  refine ⟨?_,hs.free_add_tips hτ hB,hs.card_eq hτ hB⟩
  obtain ⟨u,_,rfl⟩ := mem_image.mp hB
  exact hs.2 u

/-- The normalized mass, with zero for all excluded sets. -/
noncomputable def sideMoment (τ : V → V) (p : ℕ) (S : Finset (V × V)) : ℝ := by
  classical
  exact if Valid τ S then mass (pairs τ S) len / coeff p 0 else 0

theorem sideMoment_invalid (p : ℕ) (hs : ¬ Valid τ S) : sideMoment τ p S = 0 := by
  simp [sideMoment,hs]

theorem sideMoment_valid (p : ℕ) (hs : Valid τ S) :
    sideMoment τ p S = mass (pairs τ S) len / coeff p 0 := by
  simp [sideMoment,hs]

theorem zero_coeff_pos (p : ℕ) : 0 < coeff p 0 := by
  simp only [coeff,pow_zero,one_mul,range_zero,prod_empty]
  exact prod_pos fun _ _ => by positivity

theorem valid_empty (τ : V → V) : Valid τ ∅ := by
  refine ⟨isMatching_empty,fun u => ⟨u,?_⟩⟩
  exact mem_sdiff.mpr ⟨self_mem _ _ _,by simp [covered]⟩

theorem sideMoment_empty (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) : sideMoment τ p ∅ = 1 := by
  have hc := (valid_empty τ).counts hτ
  have he := card_pairs_add_half_covered ht hV hc
  simp [covered] at he
  have hz : ∀ B ∈ pairs τ ∅, len B = 0 := by
    have ha := sum_len_pairs_le_card hc
    intro B hB
    have hb := single_le_sum (f := len) (fun i _ => Nat.zero_le (len i)) hB
    simp only [card_empty] at ha
    omega
  rw [sideMoment_valid _ (valid_empty τ), mass_unit _ _ hz, he, div_self (zero_coeff_pos _).ne']

private theorem part_swap (τ : V → V) (S : Finset (V × V)) (u v : V) :
    part τ (insert (u,v) S) = part τ (insert (v,u) S) := by
  funext w
  ext z
  simp only [mem_part,Linked,Respects,forall_mem_insert]
  simp [eq_comm]

theorem sideMoment_swap (τ : V → V) (p : ℕ) (S : Finset (V × V)) (u v : V) :
    sideMoment τ p (insert (u,v) S) = sideMoment τ p (insert (v,u) S) := by
  have hh : Valid τ (insert (u,v) S) ↔ Valid τ (insert (v,u) S) := by
    simp only [Valid,isMatching_insert_swap u v S,part_swap τ S u v,free,covered_insert]
    rw [insert_comm u v]
  by_cases h : Valid τ (insert (u,v) S)
  · rw [sideMoment_valid _ h,sideMoment_valid _ (hh.mp h)]
    simp only [pairs,parts,part_swap τ S u v]
  rw [sideMoment_invalid _ h,sideMoment_invalid _ (mt hh.mpr h)]

theorem sideMoment_diag (τ : V → V) (p : ℕ) (S : Finset (V × V)) (u : V) :
    sideMoment τ p (insert (u,u) S) = 0 :=
  sideMoment_invalid _ (fun h => isMatching_insert_diag u S h.1)

theorem sideMoment_tau (hτ : Function.Involutive τ) (p : ℕ) (S : Finset (V × V)) (u : V) :
    sideMoment τ p (insert (u,τ u) S) = 0 := by
  apply sideMoment_invalid
  intro h
  have hsmall : Valid τ (insert (u,τ u) ∅) := h.mono (singleton_subset_iff.mpr (mem_insert_self _ _))
  exact hsmall.parts_ne_of_insert hτ (by simp [covered]) (by simp [covered])
    (part_eq.mpr (linked_tau _ _ _))

theorem Valid.budget (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hs : Valid τ S) :
    p ≤ (pairs τ S).card + S.card ∧ (∑ B ∈ pairs τ S, len B) ≤ S.card := by
  have hc := hs.counts hτ
  have ha := card_pairs_add_half_covered ht hV hc
  have hb := covered_card_le S
  exact ⟨by omega,sum_len_pairs_le_card hc⟩

theorem sideMoment_pos (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hb : 11*S.card ≤ p) (hs : Valid τ S) :
    0 < sideMoment τ p S := by
  obtain ⟨ha,hq⟩ := hs.budget hτ ht hV
  obtain ⟨hc,hl,_⟩ := bounds (pairs τ S) len (by omega)
  rw [sideMoment_valid _ hs]
  exact div_pos ((mul_pos (by norm_num) hc).trans_le hl) (zero_coeff_pos p)

theorem sideMoment_nonneg (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hb : 11*S.card ≤ p) :
    0 ≤ sideMoment τ p S := by
  by_cases hs : Valid τ S
  · exact (sideMoment_pos hτ ht hV hb hs).le
  rw [sideMoment_invalid _ hs]

#print axioms sideMoment_swap
#print axioms sideMoment_empty
#print axioms sideMoment_tau
#print axioms sideMoment_pos

end TerminalChains
