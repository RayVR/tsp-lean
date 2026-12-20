import ComponentBorders
import PivotalEdges

/-!
# Pivotal comparison

The comparison starts at `k` components and ends at one component.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private lemma rate_pos {k d m i : ℕ} (hi : 1 ≤ i) (hm : 2 ≤ m) :
    0 < rate k d m i := by
  have hmul : m ≤ i * m := Nat.le_mul_of_pos_left m (by omega)
  unfold rate
  omega

private lemma rate_lt_succ {k d m i : ℕ} (hm : 2 ≤ m) :
    rate k d m i < rate k d m (i + 1) := by
  have hmul : (i + 1) * m = i * m + m := by ring
  unfold rate
  omega

private lemma rate_strictMono {k d m : ℕ} (hm : 2 ≤ m) :
    StrictMono (rate k d m) :=
  strictMono_nat_of_lt_succ fun _ => rate_lt_succ hm

private lemma rateList_cons (k d m n i : ℕ) :
    (List.range (n + 1)).map (fun j => rate k d m (j + i + 1)) =
      rate k d m (i + 1) :: (List.range n).map (fun j => rate k d m (j + (i + 1) + 1)) := by
  refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
  cases idx with
  | zero => simp
  | succ j =>
    simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    congr 1
    omega

omit [Fintype V] [DecidableEq V] in
theorem pivotal_compare {k d m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (f : Finset E → ℕ) (hanti : ∀ X Y, X ⊆ Y → f Y ≤ f X)
    (hcap : ∀ X, f X ≤ k)
    (hr : ∀ i, 2 ≤ i → i ≤ k → ∀ X, f X = i →
      rate k d m i ≤ (univ.filter fun e => f (insert e X) < i).card) :
    ∀ q : ℝ, 0 < q → q ≤ 1 → curve (rates k d m) q ≤ mass (draw q) (fun X => f X ≤ 1) := by
  have hmono : StrictMono (rate k d m) := rate_strictMono hm
  have hind : ∀ n : ℕ, n < k → ∀ q : ℝ, 0 < q → q ≤ 1 →
      curve ((List.range n).map fun j => rate k d m (j + (k - n) + 1)) q ≤
        mass (draw q) (fun X => f X ≤ k - n) := by
    intro n
    induction n with
    | zero =>
      intro _ q _ _
      simp only [List.range_zero, List.map_nil, Nat.sub_zero, curve_one]
      have hmass : mass (draw q) (fun X => f X ≤ k) = 1 := by
        simpa [mass, hcap] using draw_sum (E := E) q
      rw [hmass]
    | succ n ih =>
      intro hn
      set i := k - (n + 1)
      have hik : i + 1 = k - n := by omega
      rw [rateList_cons k d m n i]
      let rs := (List.range n).map (fun j => rate k d m (j + (i + 1) + 1))
      have hrpos : 0 < rate k d m (i + 1) := rate_pos (by omega) hm
      have hrs : ∀ t ∈ rs, rate k d m (i + 1) < t := by
        intro t ht
        simp only [rs, List.mem_map, List.mem_range] at ht
        rcases ht with ⟨j, _, rfl⟩
        exact hmono (by omega)
      obtain ⟨hB1, hBcont, hBderiv⟩ := curve_step hrpos hrs
      have hIH : ∀ q : ℝ, 0 < q → q ≤ 1 →
          curve rs q ≤ mass (draw q) (fun X => f X ≤ i + 1) := by
        simpa [rs, hik] using ih (by omega)
      refine scalar_compare (C := fun q => mass (draw q) (fun X => f X ≤ i + 1))
        (r := rate k d m (i + 1)) (mass_continuous _) hBcont ?_ ?_
      · rw [hB1, mass_at_one]
        split_ifs <;> norm_num
      · intro q hq0 hq1
        have hstep : ∀ X : Finset E, f X = i + 1 →
            rate k d m (i + 1) ≤ (univ.filter fun e => f (insert e X) ≤ i).card := by
          intro X hX
          simpa [Nat.lt_succ_iff] using hr (i + 1) (by omega) (by omega) X hX
        obtain ⟨a, ha, hFa⟩ := mass_decrease hq0 hq1 f hanti (rate k d m (i + 1)) hstep
        obtain ⟨b, hb, hBb⟩ := hBderiv q hq0
        refine ⟨a, b, ha, hb, hFa, ?_⟩
        rw [hBb]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hIH q hq0 hq1.le) _) (Nat.cast_nonneg _)
  have h1 : k - (k - 1) = 1 := by omega
  simpa [rates, h1] using hind (k - 1) (by omega)

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.pivotal_compare

/-!
# Rate bounds for a partition

Add the cut sizes of the parts and subtract the exterior cut size.
Each edge between parts contributes two to the difference.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private lemma min_sum_le_sum_min {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (b : ℕ) :
    min b (∑ i ∈ s, f i) ≤ ∑ i ∈ s, min b (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    omega

theorem cluster_rates {m : ℕ} (hp : ∀ A : Finset V, A.Nonempty → A ≠ univ →
        A.card ≤ 8 → width A.card ≤ (border g A).card)
    (hg : Wide g) (hne : U ≠ univ) (hu : U.card ≤ 8)
    (hmin : ∀ A : Finset V, A.Nonempty → A ⊂ U → m ≤ (across g U A).card)
    (P : Finpartition U) (h : 2 ≤ P.parts.card) :
    rate U.card (border g U).card m P.parts.card ≤
      ((inside g U).filter fun e => P.part (g e).1 ≠ P.part (g e).2).card := by
  have hAne : ∀ {A}, A ∈ P.parts → A.Nonempty := fun hA => P.nonempty_of_mem_parts hA
  have hAssub : ∀ {A}, A ∈ P.parts → A ⊂ U := fun {A} hA => by
    obtain ⟨B, hB, hBA⟩ := Finset.exists_mem_ne (by omega : 1 < P.parts.card) A
    obtain ⟨b, hb⟩ := hAne hB
    have hbA : b ∉ A := Finset.disjoint_left.mp (P.disjoint hB hA hBA) hb
    exact Finset.ssubset_iff_subset_ne.mpr ⟨P.le hA, fun hEq => hbA (hEq ▸ P.le hB hb)⟩
  have hAuniv : ∀ {A}, A ∈ P.parts → A ≠ univ := fun {A} hA hEq =>
    hne (eq_univ_of_forall fun v => P.le hA (hEq ▸ mem_univ v))
  rw [rate]
  refine max_le ?_ ?_
  · have hsum : P.parts.card * m ≤ ∑ A ∈ P.parts, (across g U A).card := by
      calc P.parts.card * m = ∑ _A ∈ P.parts, m := by simp
        _ ≤ ∑ A ∈ P.parts, (across g U A).card :=
          sum_le_sum fun A hA => hmin A (hAne hA) (hAssub hA)
    have hacc := across_sum (g := g) U P
    omega
  · have hUne : U.Nonempty := by
      obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < P.parts.card)
      exact (hAne hA).mono (P.le hA)
    have hwidth : ∑ A ∈ P.parts, (6 + 2 * min 2 (A.card - 1)) ≤
        ∑ A ∈ P.parts, (border g A).card := by
      refine sum_le_sum fun A hA => ?_
      have hlt : A.card < U.card := card_lt_card (hAssub hA)
      have hw := hp A (hAne hA) (hAuniv hA) (by omega)
      rw [width, if_neg (by omega)] at hw
      exact hw
    have hcard : ∑ A ∈ P.parts, (A.card - 1) + P.parts.card = U.card := by
      have h1 : ∑ A ∈ P.parts, (A.card - 1) + ∑ _A ∈ P.parts, 1 =
          ∑ A ∈ P.parts, A.card := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun A hA => ?_
        have hpos := (hAne hA).card_pos
        omega
      simpa [P.sum_card_parts] using h1
    have hmin_sum : min 2 (U.card - P.parts.card) ≤
        ∑ A ∈ P.parts, min 2 (A.card - 1) := by
      have heq : U.card - P.parts.card = ∑ A ∈ P.parts, (A.card - 1) := by omega
      rw [heq]
      exact min_sum_le_sum_min P.parts (fun A => A.card - 1) 2
    have hexpand : ∑ A ∈ P.parts, (6 + 2 * min 2 (A.card - 1)) =
        P.parts.card * 6 + 2 * ∑ A ∈ P.parts, min 2 (A.card - 1) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
    have hborder := border_sum (g := g) U P
    obtain ⟨t, ht⟩ := (hg U hUne hne).2
    omega

#print axioms cluster_rates

end
end RailBridge.Uniform

/-!
# Cluster pivots and independent clusters

The internal edges determine connectivity on a shore.
For a component, all exterior edges must have value zero.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] in
private lemma clusters_insert_border {e : E} (he : e ∈ border g U) :
    clusters g (insert e X) U = clusters g X U := by
  have hnot : e ∉ inside g U := fun hi => by
    obtain ⟨h1, h2⟩ := mem_inside.mp hi
    exact mem_border.mp he ⟨fun _ => h2, fun _ => h1⟩
  have hinter : insert e X ∩ inside g U = X ∩ inside g U :=
    insert_inter_of_not_mem hnot
  have hpaths : paths g (insert e X) U = paths g X U := by
    ext v u
    simp only [paths, hinter]
  exact congrArg (fun s : Setoid V => by classical exact Finpartition.ofSetSetoid s U) hpaths

theorem cluster_pivots {m i : ℕ} (hp : ∀ A : Finset V, A.Nonempty → A ≠ univ →
        A.card ≤ 8 → width A.card ≤ (border g A).card)
    (hg : Wide g) (hne : U ≠ univ) (hu : U.card ≤ 8)
    (hmin : ∀ A, A.Nonempty → A ⊂ U → m ≤ (across g U A).card)
    (hi : 2 ≤ i) (hc : (clusters g X U).parts.card = i) :
    rate U.card (border g U).card m i ≤
      (univ.filter fun e => (clusters g (insert e X) U).parts.card < i).card := by
  have hrate := cluster_rates hp hg hne hu hmin (clusters g X U) (hc.symm ▸ hi)
  rw [hc] at hrate
  refine hrate.trans (card_le_card fun e he => ?_)
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  exact hc ▸ join_edge he.1 he.2

theorem independent_cluster (hn : U.Nonempty) (q : ℝ) :
    mass (draw q) (fun X => U ∈ (clusters g X univ).parts) =
      q ^ (border g U).card * mass (draw q) (fun X => (clusters g X U).parts.card ≤ 1) := by
  have hpred : (fun X : Finset E => U ∈ (clusters g X univ).parts) =
      (fun X => (clusters g X U).parts.card ≤ 1 ∧ Disjoint X (border g U)) := by
    funext X
    apply propext
    rw [mem_clusters, across_full, joins_iff hn]
    have hpos : 0 < (clusters g X U).parts.card := by
      obtain ⟨v, hv⟩ := hn
      exact card_pos.mpr ⟨_, ((clusters g X U).part_mem).mpr hv⟩
    have hle : (clusters g X U).parts.card = 1 ↔ (clusters g X U).parts.card ≤ 1 := by omega
    simp only [hn, subset_univ, true_and, hle]
  rw [hpred]
  exact draw_off q (fun X => (clusters g X U).parts.card ≤ 1) (border g U)
    (fun X e he => by dsimp only; rw [clusters_insert_border he])

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.cluster_pivots
#print axioms RailBridge.Uniform.independent_cluster
