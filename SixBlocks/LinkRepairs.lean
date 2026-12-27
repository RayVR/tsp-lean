import SixBlocks.LinkCycles

/-!
# One repair in twenty-four rows on each link

At minimum cut six, the uniform component estimate pays one unit for
each twenty-four assignments. The integral packing theorem gives a
fixed repair set for each row.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired CycleMixture

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [DecidableEq E] in
private theorem six_fits (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f) :
    Fits g (fun _ => 0) 0 1 (1/12) := by
  intro S hs hn k hk
  have hk' : 3 ≤ k := by have := six_border h6 S hs hn; omega
  have hp : (8 : ℝ) ≤ 2^k := by
    exact le_trans (show (8 : ℝ) ≤ 2^3 by norm_num)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk')
  have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) hp
  have hh' : (3 : ℝ) ≤ k := by exact_mod_cast hk'
  rw [sub_self,zero_mul,add_zero]
  linarith only [hh,hh']

variable [Nonempty V]

theorem link_rank (he : EvenState g univ)
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f) (b : Bool) (P : Finset E) :
    24 * (∑ x : ↥(allCycles g), repairRank g (color (ink x) b) P) ≤
      (allCycles g).card * P.card := by
  let D := univ \ P
  let F (S : Finset E) := ((clusters g (S ∪ D) univ).parts.card : ℝ) - 1
  have hq : 24 * ∑ S, cycleWeight g S * F S ≤ (P.card : ℝ) := by
    obtain ⟨_,_,_,h⟩ := (six_fits h6).price (six_join h6) he (by simp) zero_le_one
      le_rfl (by norm_num) D
    rw [show univ \ D = P by ext; simp [D],sub_self,zero_mul,add_zero] at h
    unfold F
    linarith only [h]
  have hall : Connected g univ :=
    connected_of_four_cuts (fun f hf => (by decide : 4 ≤ 6).trans (h6 f hf))
  have h (S : Finset E) : (repairRank g S P : ℝ) ≤ F S := by
    obtain ⟨f,hf,hn⟩ := repair_rank_labels hall S P
    rw [← hn]
    exact label_bound f (fun e he => hf e ((mem_union.mp he).imp_right fun hd =>
      (mem_sdiff.mp hd).2))
  have h' : (24 : ℝ) * (∑ x : ↥(allCycles g), (repairRank g (color (ink x) b) P : ℝ)) ≤
      ((allCycles g).card : ℝ) * P.card := by
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h (color (ink x) b))
      (by norm_num : (0 : ℝ) ≤ 24)) ?_
    rw [ink_mean he b F,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  exact_mod_cast h'

abbrev Samples (g : E → V × V) := ↥(allCycles g) × Fin 3 × Fin 4 × Bool

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem samples_card (g : E → V × V) : Fintype.card (Samples g) = 24 * (allCycles g).card := by
  simp [Samples,Nat.mul_comm]

theorem link_repairs (he : EvenState g univ)
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f) :
    ∃ Z : Samples g × Bool → Finset E,
      (∀ j, Connected g (color (ink j.1.1) j.2 ∪ Z j)) ∧
      ∀ e, copies Z e ≤ 2 * (allCycles g).card := by
  have hall : Connected g univ :=
    connected_of_four_cuts (fun f hf => (by decide : 4 ≤ 6).trans (h6 f hf))
  let S (j : Samples g × Bool) := color (ink j.1.1) j.2
  refine repair_pack (g := fun _ => g) (S := S) (b := fun _ => 2 * (allCycles g).card)
    (fun _ => hall) fun P => ?_
  have hh (b : Bool) : ∑ j : Samples g, repairRank g (color (ink j.1) b) P ≤
      (allCycles g).card * P.card := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      smul_eq_mul,← mul_sum]
    exact link_rank he h6 b P
  rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool,sum_const,smul_eq_mul]
  exact (Nat.add_le_add (hh true) (hh false)).trans_eq (by ring)

#print axioms link_rank
#print axioms link_repairs

end
end RailBridge.SixBlock
