import FactorSwaps.Sides
import CycleMixtures.Exits

/-!
# Six cities beyond a free part

In each factor take a smallest union of cycles that contains the part.
For a cut with ten exits the two unions have at least five more cities
in total than two copies of the part. Even orders give the sixth.
-/

namespace RailBridge.FactorSwap
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {n : ℕ} {X Y : Finset E} {A B : Finset V} {v : V}

open CycleMixture

omit [Fintype E] [DecidableEq E] in
theorem Closed.even (hc : Closed g X A) (h : EvenParts g X) : Even A.card := by
  have he := h (fun v => if v ∈ A then 1 else 0)
    (fun e he => by simp [hc e he])
  have hz : (A.card : ZMod 2) = 0 := by simpa [← sum_filter] using he
  exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz)

omit [Fintype E] [DecidableEq E] in
private theorem minimum_outside (g : E → V × V) (X : Finset E) (B : Finset V) :
    ∃ m : ℕ, (∃ A, B ⊆ A ∧ Closed g X A ∧ (A \ B).card = m) ∧
      ∀ A, B ⊆ A → Closed g X A → m ≤ (A \ B).card := by
  classical
  let S := univ.filter fun A : Finset V => B ⊆ A ∧ Closed g X A
  have ht : univ ∈ S := mem_filter.mpr ⟨mem_univ _,subset_univ _,fun _ _ => by simp⟩
  obtain ⟨A,ha,hmin⟩ := exists_min_image S (fun A => (A \ B).card) ⟨_,ht⟩
  obtain ⟨hb,hc⟩ := (mem_filter.mp ha).2
  exact ⟨_,⟨A,hb,hc,rfl⟩,fun T hs hf => hmin T (mem_filter.mpr ⟨mem_univ _,hs,hf⟩)⟩

def outside (g : E → V × V) (X : Finset E) (B : Finset V) : ℕ :=
  Classical.choose (minimum_outside g X B)

def rebate (g : E → V × V) (X : Finset E) (B : Finset V) : ℝ :=
  min (1/2) (outside g X B / (12:ℝ))

private theorem outside_bound (hX : Two g X) (he : EvenParts g X) (B : Finset V) :
    (X ∩ border g B).card ≤ 2 * outside g X B ∧ Even (outside g X B + B.card) := by
  obtain ⟨A,hs,hc,hm⟩ := (Classical.choose_spec (minimum_outside g X B)).1
  rw [outside,← hm,card_sdiff_add_card_eq_card hs]
  exact ⟨exits_le hX hs hc,hc.even he⟩

omit [Fintype E] [DecidableEq E] in
theorem outside_credit (g : E → V × V) (X : Finset E) {w : V → ℝ}
    (hw : ∀ v, 1/12 ≤ w v) : Credit g X w (rebate g X) := by
  intro B
  refine ⟨min_le_left _ _,fun A hs hc => (min_le_right _ _).trans ?_⟩
  have h : (outside g X B : ℝ) ≤ (A \ B).card := by
    exact_mod_cast (Classical.choose_spec (minimum_outside g X B)).2 A hs hc
  refine le_trans ?_ (sum_le_sum (s := A \ B) fun i _ => hw i)
  rw [sum_const,nsmul_eq_mul]
  linarith

theorem six_outside (hx : Two g X) (hy : Two g (univ \ X))
    (he : EvenParts g X) (hf : EvenParts g (univ \ X))
    (hb : 10 ≤ (border g B).card) :
    6 ≤ outside g X B + outside g (univ \ X) B := by
  have hsplit : (X ∩ border g B).card + ((univ \ X) ∩ border g B).card =
      (border g B).card := by
    have heq : (univ \ X) ∩ border g B = border g B \ X := by ext; simp; tauto
    rw [heq,inter_comm]
    exact card_inter_add_card_sdiff _ _
  obtain ⟨hx',i,hi⟩ := outside_bound hx he B
  obtain ⟨hy',j,hj⟩ := outside_bound hy hf B
  omega

theorem pair_rebate (hx : Two g X) (hy : Two g (univ \ X))
    (he : EvenParts g X) (hf : EvenParts g (univ \ X))
    (hb : 10 ≤ (border g B).card) :
    2 - rebate g X B - rebate g (univ \ X) B ≤ 3/2 := by
  have h : (6:ℝ) ≤ outside g X B + (outside g (univ \ X) B : ℝ) := by
    exact_mod_cast six_outside hx hy he hf hb
  unfold rebate
  simp only [min_def]
  split_ifs <;> linarith

#print axioms six_outside
#print axioms pair_rebate

end
end RailBridge.FactorSwap
