import CableStar
import FrameCover
import PetersenLinks

/-!
# The cost of connections in a cubic core

An even set can omit vertices. A second edge set must connect all components.
Isolated vertices count as components. Charge only the second set.
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {d : B × Fin 3 ≃ E × Bool}

def CorePrices (d : B × Fin 3 ≃ E × Bool) (β : ℝ) : Prop :=
  ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
    ∃ A R : Finset E, (∀ b, Even (A ∩ star (cable d) b).card) ∧
      Connected (cable d) (A ∪ R) ∧ (∑ e ∈ R, w e) ≤ β * ∑ e, w e

/-- One set costs no more than the mean when all cables have equal frequency. -/
theorem light_set {m k : ℕ} (hm : 0 < m) {L : Fin m → Finset E}
    (hL : ∀ e, (univ.filter fun i => e ∈ L i).card = k) (w : E → ℝ) :
    ∃ i, (m : ℝ) * (∑ e ∈ L i, w e) ≤ k * ∑ e, w e := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => ∑ e ∈ L i, w e)
    ⟨⟨0,hm⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  calc
    _ = ∑ _ : Fin m, ∑ e ∈ L i, w e := by simp
    _ ≤ ∑ j : Fin m, ∑ e ∈ L j, w e := sum_le_sum hi
    _ = ∑ j : Fin m, ∑ e, if e ∈ L j then w e else 0 := by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter,sum_const,hL,nsmul_eq_mul]

variable [Nonempty B]

/-- One of the two connections costs at most half the price of the selected matching. -/
theorem frame_prices (hd : Distinct d) (hc : ThreeCuts d) : CorePrices d (1/6) := by
  obtain ⟨k,⟨F⟩⟩ := frame_exists d hd hc none
  intro w _
  obtain ⟨i,hi⟩ := light_set (by have := F.pos; omega) F.count w
  let L := fun c => (F.M i).filter fun e =>
    some e ≠ (none : Option E) ∧ F.sign i (cable d e).1 = c
  have hsum : (∑ e ∈ L true, w e) + (∑ e ∈ L false, w e) = ∑ e ∈ F.M i, w e := by
    simp only [L,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases F.sign i (cable d e).1 <;> simp
  have hsmall : ∃ c, 2 * (∑ e ∈ L c, w e) ≤ ∑ e ∈ F.M i, w e := by
    by_cases hl : (∑ e ∈ L true, w e) ≤ ∑ e ∈ L false, w e
    · exact ⟨true,by linarith⟩
    exact ⟨false,by linarith⟩
  obtain ⟨c,hc'⟩ := hsmall
  refine ⟨(F.M i)ᶜ,L c,?_,F.join i c,?_⟩
  · intro b
    rw [cable_degree hd]
    simp only [mem_compl,F.unique]
    generalize F.index i b = j
    fin_cases j <;> decide
  have hk : (0 : ℝ) < k := by exact_mod_cast F.pos
  push_cast at hi
  have ha : 3 * (∑ e ∈ F.M i, w e) ≤ ∑ e, w e := by
    apply le_of_mul_le_mul_left _ hk
    linarith
  linarith

#print axioms frame_prices

end
end RailBridge.Branch

namespace Petersen.Blocks
open Finset RailBridge.Branch

theorem petersen_prices : CorePrices incidence (1/15) := by
  obtain ⟨A,R,hd,hc,hr⟩ := petersen_links
  intro w _
  obtain ⟨i,hi⟩ := light_set (by decide) hr w
  refine ⟨A i,R i,fun b => by rw [hd]; decide,hc i,?_⟩
  norm_num at hi
  linarith

#print axioms petersen_prices
end Petersen.Blocks
