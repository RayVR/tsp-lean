import BranchRows.SixJoined
import BranchRows.SixTables
import BranchRows.SixRelabel
import BranchRows.SixRepairCost
import PriceAtoms
import JointRankLaw

/-!
# Root prices on arbitrary six-regular networks of complete bipartite blocks
-/

namespace RailBridge.Branch.Generic
open Finset Paired Uniform
open scoped Classical
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}

private theorem canonical_prices
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (r : B) : RootedPrices (graphSix a) (r,false,0) := by
  let e := (a (r,false,0)).1
  letI : Nontrivial B := ⟨⟨_,_,baseSix_loopless hd e⟩⟩
  letI : Nonempty (EvenColors (baseSix a)) := ⟨⟨fun _ => false, by intro; simp⟩⟩
  intro w hw C hC h0
  choose p hp hc' using fun b v =>
    (hC (b,v)).read (portsSix_injective a b v) (portsSix_star hd b v)
  apply reply_of_mixtures hC (portsSix_injective a r (false,0)) (portsSix_star hd r (false,0))
  intro s
  choose R h using fun b =>
    block_rows sixLayout (if b = r then some (false,0) else none) s
      (by split <;> simp only [reduceCtorEq, if_false, if_true]
          · exact six_root s
          · exact six_whole) (p b) (hp b)
  obtain ⟨H,ha,_,_,hcost⟩ :=
    graphSix_repair_cost hd hc r w hw (localFix R r) (localFix_subset hd R r)
      (localFix_frequency hd hc h)
  have hpar := paint_parity hd h
  let N : ℝ := Fintype.card (Sample a)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨Sample a,inferInstance,fun _ => N⁻¹,paint R,allFix R r H,
    fun _ => inv_nonneg.mpr hn.le,?_,hpar,paint_away hd h ha,?_,?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  · intro z
    rw [← mul_sum,mean_state_six hd hc,(h r).root _ (if_pos rfl) z]
    change N⁻¹ * (N * (4 * (4 : ℕ) * _) / 48) = _
    push_cast
    field_simp
    ring
  · rw [← mul_sum,sum_add_distrib,← mul_sum]
    apply (inv_mul_le_iff₀ hn).mpr
    refine add_le_of_le_of_nonpos hcost ?_
    rw [sum_comm]
    refine sum_nonpos ?_
    rintro ⟨b,v⟩ _
    by_cases he : (b,v) = (r,false,0)
    · simp [he,h0]
    simp_rw [fun i => hc' b v _ (hpar i (b,v))]
    rw [mean_state_six hd hc]
    have hv : some v ≠ (if b = r then some (false,0) else none) := by
      split
      next hbr => exact fun e => he (Prod.ext hbr (Option.some.inj e))
      next => simp
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn.le ((h b).cost v hv)) (by norm_num)

/-- A base graph can have parallel edges. The six ports at a block
can go to any neighbors and can use either side of the bipartition. -/
theorem six_rooted (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (u : B × Hub) : RootedPrices (graphSix a) u :=
  graphSix_rootedPrices hd hc u fun _ hd' hc' => canonical_prices hd' hc' u.1

open FractionalCuts TSPRealTours in
/-- The same distribution works for every symmetric metric on the expansion. -/
theorem six_tours (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (u : B × Hub) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List (B × Hub)),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour u (l i)) ∧
      ∀ c : B × Hub → B × Hub → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c u (l i) u) ≤
        (4 / 3 - 2 / (3 * (Fintype.card (B × Hub) : ℝ))) *
          objective c (graphPoint 4 (graphSix a)) := by
  letI : Nonempty B := ⟨u.1⟩
  letI : Nontrivial (B × Hub) := ⟨(u.1,false,0),(u.1,true,0),by simp⟩
  exact half_tours_of_rooted_prices (graphSix_quartic hd hc)
    (graphSix_loopless hd) (six_rooted hd hc) u

#print axioms six_rooted
#print axioms six_tours

end
end RailBridge.Branch.Generic
