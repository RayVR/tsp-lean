import FactorExtraction
import FractionalCuts
import JointFee

/-!
# Weighted repair forest for a two-factor

A real weight matrix with cut weight 12 or more on each cut that is constant on a two-factor
gives a deterministic repair set.
The capacity of each ordered pair `(i, j)` is equal to `z i j / 12`.
The sum of the class cuts counts each ordered pair between different classes one time.
The `RailBridge.joint_fee` theorem then gives a repair set that is disjoint from the two-factor
with cost `objective c z / 6` or less.
A city deficit function with total sum 12 or less keeps the same cost limit.
-/

namespace PricedForest

open Finset
open scoped BigOperators

noncomputable section

/-- The set of all ordered pairs connects each finite vertex set. -/
theorem connected_id_univ {V : Type} [Fintype V] :
    RailBridge.Connected (id : V × V → V × V) Finset.univ := by
  intro f hf i j
  exact hf (i, j) (mem_univ (i, j))

/-- The sum of cut weights on all fibers of `g` counts each ordered pair between
different classes one time. -/
theorem sum_cutWeight_fibers {V : Type} [Fintype V] [DecidableEq V]
    (z : V → V → ℝ) (g : V → V) :
    (∑ q ∈ univ.image g, FractionalCuts.cutWeight z (univ.filter fun v => g v = q)) =
      ∑ p ∈ univ.filter (fun p : V × V => g p.1 ≠ g p.2), z p.1 p.2 := by
  have hfiber (q : V) :
      FractionalCuts.cutWeight z (univ.filter fun v => g v = q) =
        ∑ u ∈ univ.filter (fun v => g v = q),
          ∑ v ∈ univ.filter (fun v => g u ≠ g v), z u v := by
    unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
    refine sum_congr rfl fun u hu => ?_
    have hgu : g u = q := (mem_filter.mp hu).2
    congr 1
    ext v
    simp [hgu, eq_comm]
  calc
    (∑ q ∈ univ.image g, FractionalCuts.cutWeight z (univ.filter fun v => g v = q))
        = ∑ q ∈ univ.image g,
            ∑ u ∈ univ.filter (fun v => g v = q),
              ∑ v ∈ univ.filter (fun v => g u ≠ g v), z u v :=
          sum_congr rfl fun q _ => hfiber q
    _ = ∑ u : V, ∑ v ∈ univ.filter (fun v => g u ≠ g v), z u v :=
          sum_fiberwise_of_maps_to
            (fun u _ => mem_image_of_mem g (mem_univ u)) _
    _ = ∑ u : V, ∑ v : V, if g u ≠ g v then z u v else 0 :=
          sum_congr rfl fun u _ => by rw [sum_filter]
    _ = ∑ p : V × V, if g p.1 ≠ g p.2 then z p.1 p.2 else 0 := by
          rw [Fintype.sum_prod_type]
    _ = ∑ p ∈ univ.filter (fun p : V × V => g p.1 ≠ g p.2), z p.1 p.2 := by
          rw [sum_filter]

/-- The deficit cut condition gives the partition inequality for capacities `z i j / 12`. -/
theorem partition_bound_deficit {V : Type} [Fintype V] [DecidableEq V]
    {y z : V → V → ℝ} (hznonneg : ∀ i j, 0 ≤ z i j)
    (a : V → ℝ) (ha : ∑ i : V, a i ≤ 12)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      (∀ i j, y i j = 1 → (i ∈ A ↔ j ∈ A)) →
      12 ≤ FractionalCuts.cutWeight z A + ∑ i ∈ A, a i)
    (P : Finset (V × V)) (g : V → V)
    (hg : ∀ e : V × V,
      e ∈ (univ.filter fun p : V × V => y p.1 p.2 = 1) ∨ e ∉ P → g e.1 = g e.2) :
    (((univ.image g).card - 1 : ℕ) : ℝ) ≤ ∑ p ∈ P, z p.1 p.2 / 12 := by
  let Q : Finset V := univ.image g
  by_cases hQ : 2 ≤ Q.card
  · have hclass (q : V) (hq : q ∈ Q) :
        12 ≤ FractionalCuts.cutWeight z (univ.filter fun v => g v = q) +
          ∑ i ∈ univ.filter (fun v => g v = q), a i := by
      let A : Finset V := univ.filter fun v => g v = q
      have hAne : A.Nonempty := by
        obtain ⟨u, _, rfl⟩ := mem_image.mp hq
        exact ⟨u, by simp [A]⟩
      have hAcne : Aᶜ.Nonempty := by
        obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := one_lt_card.mp (by omega : 1 < Q.card)
        have hother : ∃ q' ∈ Q, q' ≠ q := by
          by_cases h1 : q₁ = q
          · exact ⟨q₂, hq₂, fun h => hq₁₂ (h1.trans h.symm)⟩
          · exact ⟨q₁, hq₁, h1⟩
        obtain ⟨q', hq', hne⟩ := hother
        obtain ⟨v, _, rfl⟩ := mem_image.mp hq'
        exact ⟨v, by simp [A, hne]⟩
      have hAinv : ∀ i j, y i j = 1 → (i ∈ A ↔ j ∈ A) := by
        intro i j hij
        have heq : g i = g j := hg (i, j) (Or.inl (by simp [hij]))
        simp [A, heq]
      exact hcut A hAne hAcne hAinv
    have hsum_le :
        (12 : ℝ) * (Q.card : ℝ) ≤
          (∑ q ∈ Q, FractionalCuts.cutWeight z (univ.filter fun v => g v = q)) +
            ∑ q ∈ Q, ∑ i ∈ univ.filter (fun v => g v = q), a i := by
      calc
        (12 : ℝ) * (Q.card : ℝ) = ∑ _q ∈ Q, (12 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ q ∈ Q,
              (FractionalCuts.cutWeight z (univ.filter fun v => g v = q) +
                ∑ i ∈ univ.filter (fun v => g v = q), a i) :=
          sum_le_sum fun q hq => hclass q hq
        _ = _ := sum_add_distrib
    have ha_sum : (∑ q ∈ Q, ∑ i ∈ univ.filter (fun v => g v = q), a i) = ∑ i : V, a i :=
      sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem g (mem_univ i)) a
    have hsub : (univ.filter fun p : V × V => g p.1 ≠ g p.2) ⊆ P := by
      intro p hp
      have hne : g p.1 ≠ g p.2 := (mem_filter.mp hp).2
      by_contra hpP
      exact hne (hg p (Or.inr hpP))
    have hcut_le :
        (∑ p ∈ univ.filter (fun p : V × V => g p.1 ≠ g p.2), z p.1 p.2) ≤
          ∑ p ∈ P, z p.1 p.2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hznonneg p.1 p.2
    have hcard_cast : (((Q.card - 1 : ℕ) : ℝ)) = (Q.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Q.card), Nat.cast_one]
    rw [sum_cutWeight_fibers, ha_sum] at hsum_le
    rw [← sum_div, hcard_cast]
    linarith
  · have hzero : Q.card - 1 = 0 := by omega
    rw [hzero, Nat.cast_zero]
    exact sum_nonneg fun p _ => div_nonneg (hznonneg p.1 p.2) (by norm_num)

/-- The ordered-pair budget with capacities `z i j / 12` is equal to `objective c z / 6`. -/
theorem objective_div_six_eq {V : Type} [Fintype V]
    (c z : V → V → ℝ) :
    (∑ p : V × V, (z p.1 p.2 / 12) * c p.1 p.2) = FractionalCuts.objective c z / 6 := by
  unfold FractionalCuts.objective
  rw [Fintype.sum_prod_type]
  have hterm :
      (∑ i : V, ∑ j : V, (z i j / 12) * c i j) =
        (1 / 12 : ℝ) * ∑ i : V, ∑ j : V, c i j * z i j := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hterm]
  ring

/-- The general deficit cut condition gives a repair set that is disjoint from `S`
with cost `objective c z / 6` or less. -/
theorem priced_forest_deficit_general {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    {y z c : V → V → ℝ}
    (hznonneg : ∀ i j, 0 ≤ z i j)
    (a : V → ℝ) (ha : ∑ i : V, a i ≤ 12)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      (∀ i j, y i j = 1 → (i ∈ A ↔ j ∈ A)) →
      12 ≤ FractionalCuts.cutWeight z A + ∑ i ∈ A, a i)
    (hc : ∀ i j, 0 ≤ c i j) :
    let S : Finset (V × V) := univ.filter fun p : V × V => y p.1 p.2 = 1
    ∃ F : Finset (V × V),
      Disjoint F S ∧
      RailBridge.Connected (id : V × V → V × V) (S ∪ F) ∧
      (∑ p ∈ F, c p.1 p.2) ≤ FractionalCuts.objective c z / 6 := by
  dsimp only
  let S : Finset (V × V) := univ.filter fun p : V × V => y p.1 p.2 = 1
  have hpb :
      RailBridge.PartitionBounds
        (fun _ : Unit => (id : V × V → V × V))
        (fun _ : Unit => S)
        (fun _ : Unit => (1 : ℝ))
        (fun p : V × V => z p.1 p.2 / 12) := by
    intro P g hg
    simpa [S] using partition_bound_deficit hznonneg a ha hcut P (g ()) (hg ())
  obtain ⟨Ffam, hconn, hcost⟩ :=
    RailBridge.joint_fee
      (ends := fun _ : Unit => (id : V × V → V × V))
      (S := fun _ : Unit => S)
      (p := fun _ : Unit => (1 : ℝ))
      (b := fun p : V × V => z p.1 p.2 / 12)
      (fun _ => connected_id_univ)
      (fun _ => by norm_num)
      hpb
      (fun p : V × V => c p.1 p.2)
      (fun p => hc p.1 p.2)
  let F₀ : Finset (V × V) := Ffam ()
  let F : Finset (V × V) := F₀ \ S
  refine ⟨F, sdiff_disjoint, ?_, ?_⟩
  · have hunion : S ∪ F = S ∪ F₀ := union_sdiff_self_eq_union
    rw [hunion]
    exact hconn ()
  · calc
      (∑ p ∈ F, c p.1 p.2) ≤ ∑ p ∈ F₀, c p.1 p.2 :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ => hc p.1 p.2
      _ ≤ ∑ p : V × V, (z p.1 p.2 / 12) * c p.1 p.2 := by
        simpa [F₀] using hcost
      _ = FractionalCuts.objective c z / 6 := objective_div_six_eq c z

#print axioms priced_forest_deficit_general

end
end PricedForest
