import ResidueLevels
import PathLabels
import PermutationCost
import SilentCuts

/-!
# Prescribed increments and fractional assignments

An assignment sends mass from i only to vertices whose label is the
sum of the label at i and the prescribed increment there.
A permutation with these increments can attain the cost bound.
The increments then sum to zero on each cycle.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

open Matrix TSPRealTours FractionalCuts Layers
variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] {d : V → G}
  {c x : V → V → ℝ} {B : ℝ}

/-- The choice of labels is common to all positive entries of the matrix. -/
def Assignment (c : V → V → ℝ) (d : V → G) (B : ℝ) : Prop :=
  ∃ (a : V → G) (M : Matrix V V ℝ), M ∈ doublyStochastic ℝ V ∧
    (∀ i j, M i j ≠ 0 → a j = a i + d i) ∧ (∑ i, ∑ j, M i j * c i j) ≤ B

theorem of_perm {a : V → G} {P : Equiv.Perm V} (ha : ∀ i, a (P i) = a i + d i)
    (hp : ∑ i, c i (P i) ≤ B) : Assignment c d B := by
  refine ⟨a,P.permMatrix ℝ,permMatrix_mem_doublyStochastic,?_,(perm_cost c P).trans_le hp⟩
  intro i j hij
  by_cases h : P i = j
  · rw [← h,ha]
  simp [Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Option.mem_def,h] at hij

theorem of_tour (hd : ∑ v, d v = 0) {r : V} {l : List V}
    (hl : IsTour r l) (hp : pathCost c r l r ≤ B) : Assignment c d B := by
  obtain ⟨a,P,ha,he⟩ := tour_increments c hl hd
  exact of_perm ha (he.trans_le hp)

omit [DecidableEq V] in
/-- A large price excludes each incompatible pair. -/
theorem permitted_perm {a : V → G} (hn : ∀ i j, 0 ≤ c i j)
    (h : ∀ w : V → V → ℝ, (∀ i j, a j = a i + d i → w i j = c i j) →
      ∃ P : Equiv.Perm V, (∑ i, w i (P i)) ≤ B) :
    ∃ P : Equiv.Perm V, (∀ i, a (P i) = a i + d i) ∧ (∑ i, c i (P i)) ≤ B := by
  classical
  let w (i j : V) := if a j = a i + d i then c i j else max B 0 + 1
  have hw (i j : V) : 0 ≤ w i j := by
    unfold w
    split
    · exact hn _ _
    exact add_nonneg (le_max_right _ _) zero_le_one
  obtain ⟨P,hP⟩ := h w (fun _ _ he => if_pos he)
  have hv (i) : a (P i) = a i + d i := by
    by_contra hne
    have ht := (single_le_sum (f := fun v => w v (P v)) (fun v _ => hw v _) (mem_univ i)).trans hP
    simp only [w,if_neg hne] at ht
    linarith only [ht,le_max_left B 0]
  exact ⟨P,hv,by simpa only [w,hv,if_true] using hP⟩

theorem Assignment.permutation (ha : Assignment c d B) (hn : ∀ i j, 0 ≤ c i j) :
    ∃ (a : V → G) (P : Equiv.Perm V), (∀ i, a (P i) = a i + d i) ∧ (∑ i, c i (P i)) ≤ B := by
  obtain ⟨a,M,hm,hf,hb⟩ := ha
  refine ⟨a,permitted_perm hn fun w hw => ?_⟩
  have he (i j) : M i j * w i j = M i j * c i j := by
    by_cases h : M i j = 0
    · rw [h,zero_mul,zero_mul]
    rw [hw i j (hf i j h)]
  obtain ⟨P,hP⟩ := perm_le_fractional w hm
  simp only [he] at hP
  exact ⟨P,hP.trans hb⟩

theorem cycle_zero {a : V → G} {P : Equiv.Perm V} (ha : ∀ i, a (P i) = a i + d i)
    {g : V → V} (hg : ∀ i, g (P i) = g i) : mass g d = 0 := by
  funext y
  let S := univ.filter fun i => g i = y
  have he : S.image P = S := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ P.injective).ge
    rintro _ hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    simpa only [S,mem_filter,hg,mem_univ] using hi
  have ht : (∑ i ∈ S, a (P i)) = ∑ i ∈ S, a i := by
    rw [← sum_image P.injective.injOn,he]
  simp only [ha,sum_add_distrib,add_eq_left] at ht
  exact ht

variable [Nontrivial V] {h : ℕ}

/-- Small perimeters suffice to convert the assignment into one tour. -/
theorem assignment_tour (hh : 1 < h) (hs : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0) (hn : ∀ i j, 0 ≤ c i j)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) {d : V → Label h}
    (hc : ∀ t : ℝ, ShortAt h (level c t) d) (hx : SubtourFeasible x) (hb : Assignment c d B)
    (r : V) : ∃ l, IsTour r l ∧ pathCost c r l r ≤ B + 4 / (h:ℝ) * objective c x := by
  obtain ⟨a,P,ha,hP⟩ := hb.permutation hn
  let e (v : V) := (v,P v)
  let S := univ.image e
  have he (i : V) : e i ∈ S := mem_image_of_mem _ (mem_univ _)
  obtain ⟨F,hF,hprice⟩ := connection hh hn hc S
    (fun g hg => cycle_zero ha fun i => (hg _ (he i)).symm) hx
  have hpar (f : V → ZMod 2) : (∑ i, (f (e i).1 + f (e i).2)) = 0 := by
    simp only [e,sum_add_distrib,Equiv.sum_comp P f,CharTwo.add_self_eq_zero]
  have hj (f : V → Bool) (hf : ∀ i, f (e i).1 = f (e i).2)
      (hg : ∀ p ∈ F, f p.1 = f p.2) : ∀ i j, f i = f j := by
    apply hF f
    intro p hp
    rcases mem_union.mp hp with hu|hu
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact hf i
    exact hg p hu
  obtain ⟨l,hl,hcost⟩ := Transport.double_forest r hpar F hj hs hz ht
  refine ⟨l,hl,hcost.trans (add_le_add hP ?_)⟩
  have hh' : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  rw [div_mul_eq_mul_div,le_div_iff₀ hh']
  linarith only [hprice]

#print axioms of_tour
#print axioms Assignment.permutation
#print axioms assignment_tour

end
end RailBridge.Residues
