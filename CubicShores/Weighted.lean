import CubicShores.Prices
import HexagonAverage
import HexagonAxisWalk

/-!
# Unequal squares from a law of cubic walks

A single slot has count one. Each vertex has two such slots.
Each edge has count one in two thirds of the walks. The means
can differ between edges.
-/

namespace CubicShores
open Finset Hexagon FractionalCuts FundamentalMatch TSPRealTours RailBridge

variable {V E J : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype J] [Nonempty J] {w : Wiring V E}

omit [DecidableEq V] [Nonempty V] [DecidableEq E] in
private theorem select (d : Label V E → ℝ) (a : E → ℝ)
    (m : J → E → ℕ) (hm : ∀ j, Walk w (m j))
    (hf : ∀ e, 3 * (univ.filter fun j => m j e ≠ 1).card = Fintype.card J)
    (hb : ∀ e, 3 * (∑ j, (m j e : ℝ)) ≤ 8 * a e * Fintype.card J) (hu : ∀ e, a e ≤ 1/2) :
    ∃ j, w.estimate d (univ.filter fun e => m j e ≠ 1) (m j) ≤
      4/3 * ((∑ t, d (.inl t)) + ∑ e, ((1-a e) * w.heavyPrice d e + a e * lightPrice d e)) -
        (∑ e, min (w.heavyPrice d e) (lightPrice d e)) / 6 := by
  let U := w.unitExtra d
  let H := w.heavyPrice d
  let L := lightPrice d
  have hsum : (∑ e, U e) = ∑ t, d (.inl t) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ v, ∑ i : Slot, d (.inl (v,i+1)) :=
        (w.slot_sum (fun v i => d (.inl (v,i+1)))).symm
      _ = _ := sum_congr rfl fun v _ =>
        Equiv.sum_comp (Equiv.addRight (1 : Slot)) (fun i => d (.inl (v,i)))
  have hle : (∑ j, ∑ e, charge (U e) (H e) (L e) (m j e)) ≤
      ∑ _ : J, ∑ e, allowance (U e) (H e) (L e) (a e) := by
    rw [sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_sum]
    exact sum_le_sum fun e _ => total_charge (fun j => m j e) _ _ _ _
      (fun j => (hm j).bound e) (hf e) (hb e) (hu e)
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty hle
  refine ⟨j,?_⟩
  simp only [charge,allowance,sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,hsum] at hj
  rw [Wiring.estimate,sum_filter,sum_add_distrib]
  exact hj

theorem weighted_tour
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    (m : J → E → ℕ) (hm : ∀ j, Walk w (m j)) (hs : ∀ j v, ∃! i, m j (w.edge v i) ≠ 1)
    (hf : ∀ e, 3 * (univ.filter fun j => m j e ≠ 1).card = Fintype.card J)
    (a : E → ℝ) (hb : ∀ e, 3 * (∑ j, (m j e : ℝ)) ≤ 8 * a e * Fintype.card J)
    (hu : ∀ e, a e ≤ 1/2) (u : City V) (c : City V → City V → ℝ)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0) (ct : ∀ i j k, c i k ≤ c i j + c j k) :
    let d := fun t => c (w.link t).1 (w.link t).2
    ∃ l, IsTour u l ∧ pathCost c u l u ≤
      4/3 * objective c (squareTable w.square step heavy w.light a) -
        (∑ e, min (w.heavyPrice d e) (lightPrice d e)) / 6 := by
  intro d
  have hd (t) : 0 ≤ d t := by
    have ht := ct (w.link t).1 (w.link t).2 (w.link t).1
    rw [cz,cs (w.link t).2] at ht
    change 0 ≤ c (w.link t).1 (w.link t).2
    linarith
  obtain ⟨j,hcost⟩ := select d a m hm hf hb hu
  let M := univ.filter fun e => m j e ≠ 1
  have he (e) : m j e = 1 ↔ e ∉ M := by simp [M]
  choose h hh using fun v => (hs j v).exists
  have hp (v : V) (i : Slot) : w.edge v i ∈ M ↔ i = h v := by
    simp only [M,mem_filter,mem_univ,true_and]
    exact ⟨fun hi => (hs j v).unique hi (hh v),by rintro rfl; exact hh v⟩
  obtain ⟨b,r,z,hb',hprice⟩ := w.cheap_axis hc d hd M h hp (m j) (hm j).bound he
  obtain ⟨l,hl,ht⟩ := Walk.axis_tour h b r z hb' (hm j)
    (fun v i => (he _).trans (not_congr (hp v i))) u
  refine ⟨l,hl,?_⟩
  rw [w.objective_variable a c cs]
  exact (ht c cs cz ct).trans (hprice.trans hcost)

#print axioms weighted_tour

end CubicShores
