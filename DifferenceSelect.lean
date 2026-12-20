import MatchingMeans
import DifferenceMass
import ConnectorPrice

/-!
# Selection of a pair and a connector

The mean for all index pairs adds the connector bound, the difference cost, and the local price.
This total bound gives one pair and one disjoint connector with odd cuts.
-/

namespace RailBridge

open Finset

theorem difference_select {V E J K : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype J] [Nonempty J] [Fintype K] [DecidableEq K]
    (d : E → V × V) (hk : 4 ≤ Fintype.card K)
    (M : J → Finset E) (a : J → V → K)
    (hf : ∀ e, Fintype.card K * (univ.filter fun j => e ∈ M j).card = Fintype.card J)
    (ha : ∀ z k, Fintype.card K * (univ.filter fun j => a j z = k).card = Fintype.card J)
    (hg : Connected d univ) (hpart : PartitionBounds (fun _ : J × J => d) (fun x => symmDiff (M x.1) (M x.2))
      (fun _ => 1 / (Fintype.card (J × J) : ℝ))
      (fun _ => ((Fintype.card K : ℝ) + 3) / (3 * (Fintype.card K : ℝ)^2)))
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (Q : V → K → K → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hQ : (∑ i, ∑ j, if i = j then 0 else ∑ z, Q z i j) ≤
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1) * u) :
    ∃ (j j' : J) (S : Finset E),
      let T := symmDiff (M j) (M j')
      Disjoint S T ∧
      (∀ R ⊆ S, R.Nonempty → ∃ f : V → Bool,
        (∀ e ∈ T, f (d e).1 = f (d e).2) ∧
        Odd (R.filter fun e => f (d e).1 ≠ f (d e).2).card) ∧
      Connected d (S ∪ T) ∧
      (∑ e ∈ S, w e) + (∑ e ∈ T, w e) / 2 +
        (∑ z, if a j z = a j' z then 0 else Q z (a j z) (a j' z)) ≤
          4 / (3 * (Fintype.card K : ℝ)) * (∑ e, w e) + u := by
  set k : ℝ := (Fintype.card K : ℝ)
  have hk_pos : 0 < Fintype.card K := by omega
  have hk_ne : k ≠ 0 :=
    show (Fintype.card K : ℝ) ≠ 0 by exact_mod_cast hk_pos.ne'
  let p : J × J → ℝ := fun _ => 1 / (Fintype.card (J × J) : ℝ)
  have hcard_ne : (Fintype.card (J × J) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := J × J)
  have hp : ∀ x : J × J, 0 ≤ p x := fun _ => by positivity
  have hp_sum : (∑ x : J × J, p x) = 1 := by
    simp only [p, sum_const, card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hcard_ne
  have ht : 0 < ∑ x : J × J, p x := by
    rw [hp_sum]
    norm_num
  have hconn_cost :
      (∑ e : E, ((k + 3) / (3 * k ^ 2)) * w e) =
        ((k + 3) / (3 * k ^ 2)) * ∑ e, w e := by
    rw [← mul_sum]
  have hdiff_cost :
      (∑ x : J × J, p x * ((∑ e ∈ symmDiff (M x.1) (M x.2), w e) / 2)) =
        (k - 1) / k ^ 2 * ∑ e, w e :=
    difference_cost M hk_pos hf w
  have hlocal_cost :
      (∑ x : J × J, p x *
        ∑ z, if a x.1 z = a x.2 z then 0 else Q z (a x.1 z) (a x.2 z)) ≤ u :=
    mean_local_prices hk a ha Q u hu hQ
  have hcoeff : (k + 3) / (3 * k ^ 2) + (k - 1) / k ^ 2 = 4 / (3 * k) := by
    field_simp [hk_ne]
    ring
  have hcost :
      (∑ e : E, ((k + 3) / (3 * k ^ 2)) * w e) +
        (∑ x : J × J, p x * ((∑ e ∈ symmDiff (M x.1) (M x.2), w e) / 2)) +
        (∑ x : J × J, p x *
          ∑ z, if a x.1 z = a x.2 z then 0 else Q z (a x.1 z) (a x.2 z)) ≤
        (∑ x : J × J, p x) * (4 / (3 * k) * (∑ e, w e) + u) := by
    rw [hconn_cost, hdiff_cost, hp_sum, one_mul]
    have hsum :
        ((k + 3) / (3 * k ^ 2)) * (∑ e, w e) + (k - 1) / k ^ 2 * (∑ e, w e) =
          4 / (3 * k) * (∑ e, w e) := by
      rw [← add_mul, hcoeff]
    linarith
  obtain ⟨⟨j, j'⟩, S, _, hdisj, hodd, hconn, hbound⟩ :=
    select_connector d hg (fun x : J × J => symmDiff (M x.1) (M x.2)) p hp ht
      (fun _ => (k + 3) / (3 * k ^ 2)) hpart w hw
      (fun x : J × J => ∑ z, if a x.1 z = a x.2 z then 0 else Q z (a x.1 z) (a x.2 z))
      (4 / (3 * k) * (∑ e, w e) + u) hcost
  exact ⟨j, j', S, hdisj, hodd, hconn, hbound⟩

#print axioms difference_select

end RailBridge
