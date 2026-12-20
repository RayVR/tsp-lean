import DiamondLaw
import ColorTour

/-!
# Edge incidences of singleton components

Each singleton component of `D` gives a vertex that has no edge of `D` in its cut.
Each such vertex that is not in `S` has 4 cut edges in `univ \ D`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

omit [Fintype V] in
private lemma border_indicator_le (g : E → V × V) (i : E) (v : V) :
    (if i ∈ border g {v} then 1 else 0) ≤
      (if (g i).1 = v then 1 else 0) + (if (g i).2 = v then 1 else 0) := by
  by_cases hi : i ∈ border g {v}
  · simp only [mem_border, mem_singleton] at hi
    by_cases h1 : (g i).1 = v <;> by_cases h2 : (g i).2 = v <;> simp_all
  · simp [hi]

theorem uncovered_incidences (S : Finset V)
    (h4 : ∀ v : V, (border g {v}).card = 4) (D : Finset E) :
    let C := (clusters g D univ).parts
    let s := (C.filter fun A => A.card = 1).card
    let t := (S.filter fun v => Disjoint D (border g {v})).card
    4 * s ≤ 4 * t + ∑ i ∈ univ \ D,
      ((if (g i).1 ∈ S then 0 else 1) + (if (g i).2 ∈ S then 0 else 1)) := by
  dsimp only
  set C := (clusters g D univ).parts
  set L := C.filter fun A => A.card = 1
  set I := univ.filter fun v => Disjoint D (border g {v})
  set U := I \ S
  have hLsub : L ⊆ I.image (fun v => ({v} : Finset V)) := by
    intro A hA
    obtain ⟨hAC, hA1⟩ := mem_filter.mp hA
    obtain ⟨v, rfl⟩ := card_eq_one.mp hA1
    have hdisj : Disjoint D (border g {v}) := by
      have h := (mem_clusters.mp hAC).2.2.2
      rwa [across_full] at h
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hdisj⟩, rfl⟩
  have hLs : L.card ≤ I.card := (card_le_card hLsub).trans card_image_le
  have hIS : I ∩ S = S.filter fun v => Disjoint D (border g {v}) := by
    ext v
    simp [I, and_comm]
  have hIcard : U.card + (S.filter fun v => Disjoint D (border g {v})).card = I.card := by
    rw [← hIS]
    exact card_sdiff_add_card_inter I S
  have hUbound : 4 * U.card ≤ ∑ i ∈ univ \ D,
      ((if (g i).1 ∈ S then 0 else 1) + (if (g i).2 ∈ S then 0 else 1)) := by
    calc
      4 * U.card = ∑ _v ∈ U, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ v ∈ U, (border g {v}).card := sum_congr rfl fun v _ => (h4 v).symm
      _ = ∑ v ∈ U, ∑ i ∈ univ \ D, (if i ∈ border g {v} then 1 else 0) := by
        refine sum_congr rfl fun v hv => ?_
        have hdisj : Disjoint D (border g {v}) := (mem_filter.mp (mem_sdiff.mp hv).1).2
        rw [show ∑ i ∈ univ \ D, (if i ∈ border g {v} then 1 else 0) =
            ((univ \ D).filter fun i => i ∈ border g {v}).card by rw [sum_boole]; rfl]
        congr 1
        ext i
        simp only [mem_filter, mem_sdiff, mem_univ, true_and, iff_and_self]
        exact fun hi => disjoint_right.mp hdisj hi
      _ = ∑ i ∈ univ \ D, ∑ v ∈ U, (if i ∈ border g {v} then 1 else 0) := sum_comm
      _ ≤ ∑ i ∈ univ \ D, ((if (g i).1 ∈ S then 0 else 1) + (if (g i).2 ∈ S then 0 else 1)) := by
        refine sum_le_sum fun i _ => ?_
        calc
          ∑ v ∈ U, (if i ∈ border g {v} then 1 else 0)
            ≤ ∑ v ∈ U, ((if (g i).1 = v then 1 else 0) + (if (g i).2 = v then 1 else 0)) :=
              sum_le_sum fun v _ => border_indicator_le g i v
          _ = (if (g i).1 ∈ U then 1 else 0) + (if (g i).2 ∈ U then 1 else 0) := by
              rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
          _ ≤ (if (g i).1 ∈ S then 0 else 1) + (if (g i).2 ∈ S then 0 else 1) := by
              have hle : ∀ x : V, (if x ∈ U then 1 else 0) ≤ (if x ∈ S then 0 else 1) := fun x => by
                by_cases hx : x ∈ S
                · have hnot : x ∉ U := fun h => (mem_sdiff.mp h).2 hx
                  simp [hx, hnot]
                · by_cases hu : x ∈ U <;> simp [hx, hu]
              exact Nat.add_le_add (hle _) (hle _)
  omega

end
end RailBridge.Uniform

/-!
# Switch budget for vertex selection

The singleton incidence bound and the sparse cut bound control the component excess.
Each edge of `univ \ D` adds a base weight and an endpoint weight for vertices that are not in `S`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

private lemma switch_budget_nat (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card) (hn : 4 ≤ Fintype.card V)
    (S : Finset V) (D : Finset E) :
    let C := (clusters g D univ).parts
    16 * (C.card + (C.filter fun A => A.card = 1).card) ≤
      14 * (univ \ D).card +
        (∑ i ∈ univ \ D,
          ((if (g i).1 ∈ S then 0 else 1) + (if (g i).2 ∈ S then 0 else 1))) +
        4 * (S.filter fun v => Disjoint D (border g {v})).card + 16 := by
  dsimp only
  set C := (clusters g D univ).parts
  set L := C.filter fun A => A.card = 1
  by_cases hm : 2 ≤ C.card
  · have hsub : L.card ≤ C.card := card_le_card (filter_subset _ _)
    have hinc : 4 * L.card ≤ 4 * (S.filter fun v => Disjoint D (border g {v})).card +
        ∑ i ∈ univ \ D, ((if (g i).1 ∈ S then 0 else 1) + (if (g i).2 ∈ S then 0 else 1)) :=
      uncovered_incidences S h4 D
    have hsp : 4 * L.card + 6 * (C.card - L.card) ≤
        2 * (univ \ D).card + (if C.card = 2 then 2 else 0) :=
      sparse_budget D h4 h6 hm
    split at hsp <;> omega
  · have hL : L.card = 0 := by
      by_contra hne
      obtain ⟨A, hA⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨hAC, hA1⟩ := mem_filter.mp hA
      have hsub : (univ : Finset V) ⊆ A := fun z _ => by
        have hzc : (clusters g D univ).part z ∈ C :=
          (clusters g D univ).part_mem.mpr (mem_univ _)
        have heq := card_le_one.mp (by omega : C.card ≤ 1) _ hzc _ hAC
        exact heq ▸ (clusters g D univ).mem_part_self.mpr (mem_univ z)
      have hle : Fintype.card V ≤ A.card := by
        simpa only [card_univ] using card_le_card hsub
      omega
    omega

theorem switch_budget (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card) (hn : 4 ≤ Fintype.card V)
    (S : Finset V) (D : Finset E) :
    let C := (clusters g D univ).parts
    ((C.card : ℝ) + (C.filter fun A => A.card = 1).card - 1) / 4 -
      ((S.filter fun v => Disjoint D (border g {v})).card : ℝ) / 16 ≤
      ∑ i ∈ univ \ D, ((7 : ℝ) / 32 +
      ((if (g i).1 ∈ S then 0 else 1) + (if (g i).2 ∈ S then 0 else 1)) / 64) := by
  dsimp only
  set m : ℕ := ∑ i ∈ univ \ D,
    ((if (g i).1 ∈ S then 0 else 1) + (if (g i).2 ∈ S then 0 else 1))
  have hm : (m : ℝ) = ∑ i ∈ univ \ D,
      ((if (g i).1 ∈ S then (0 : ℝ) else 1) + (if (g i).2 ∈ S then (0 : ℝ) else 1)) := by
    dsimp only [m]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> norm_num
  have hrhs : ∑ i ∈ univ \ D, ((7 : ℝ) / 32 +
      ((if (g i).1 ∈ S then (0 : ℝ) else 1) + (if (g i).2 ∈ S then (0 : ℝ) else 1)) / 64) =
      (14 * ((univ \ D).card : ℝ) + (m : ℝ)) / 64 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← hm]
    ring
  have hreal : (16 : ℝ) * (((clusters g D univ).parts.card : ℝ) +
      (((clusters g D univ).parts.filter fun A => A.card = 1).card : ℝ)) ≤
      14 * ((univ \ D).card : ℝ) + (m : ℝ) +
        4 * ((S.filter fun v => Disjoint D (border g {v})).card : ℝ) + 16 := by
    exact_mod_cast switch_budget_nat h4 h6 hn S D
  rw [hrhs]
  linarith

end
end RailBridge.Uniform

/-!
# Tours from pair excess

The complement of each even edge set is even.
A bound on the mean excess gives the joint partition inequalities.
Each color has probability one half. Each repair edge contributes two copies.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

open TSPRealTours

theorem excess_tours [Nontrivial V] (r : V) (hj : Joins g univ univ) (he : EvenState g univ)
    {I : Type} [Fintype I] {p : I → ℝ} {Y : I → Finset E}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hy : ∀ i, EvenState g (Y i)) {b : E → ℝ}
    (h : ∀ D : Finset E, (∑ i, p i * pairExcess g D (Y i)) ≤
      ∑ e ∈ univ \ D, b e) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        ∑ e, (1 / 2 + b e) * c (g e).1 (g e).2 := by
  let T : I × Bool → Finset E := fun a => if a.2 then univ \ Y a.1 else Y a.1
  have hall : Connected g univ := fun f hf u v =>
    hj u (mem_univ u) v (mem_univ v) f fun e _ => hf e (mem_univ e)
  have hu : ∀ i e, ∃! d, e ∈ T (i, d) :=
    complementary_unique T fun i => by ext e; simp [T]
  have hT : ∀ a, EvenState g (T a) := fun ⟨i, b⟩ => by
    cases b
    · exact hy i
    · exact even_rest he (hy i)
  have hb : PartitionBounds (fun _ => g) T (fun a => p a.1) b := by
    intro P f hf
    let D : Finset E := univ \ P
    have hP : univ \ D = P := by ext e; simp [D]
    have hsum : ∑ a : I × Bool, p a.1 * (((univ.image (f a)).card - 1 : ℕ) : ℝ) ≤
        ∑ a : I × Bool, p a.1 * (((clusters g (T a ∪ D) univ).parts.card : ℝ) - 1) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (label_bound (f a) ?_) (hp a.1)
      intro e he
      exact hf a e ((mem_union.mp he).imp_right fun hd => (mem_sdiff.mp hd).2)
    have hpair : ∑ a : I × Bool, p a.1 * (((clusters g (T a ∪ D) univ).parts.card : ℝ) - 1) =
        ∑ i : I, p i * pairExcess g D (Y i) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp only [T, ↓reduceIte, Bool.false_eq_true, pairExcess]
      ring
    refine hsum.trans (hpair.le.trans ((h D).trans_eq ?_))
    rw [hP]
  obtain ⟨A, _, q, l, hq, hs, hl, hcost⟩ :=
    color_partition_mixture r hall hp ht hu hT hb
  refine ⟨A, inferInstance, q, l, hq, hs, hl, ?_⟩
  intro c cs cz cn ct
  refine (hcost c cs cz cn ct).trans_eq (sum_congr rfl fun e _ => ?_)
  rw [Fintype.card_bool]
  push_cast
  ring

end
end RailBridge.Uniform

/-!
# Tour bounds with a local change of colors

A selected vertex with no free incident edge supplies one sixteenth of a unit.
The bound on each edge can differ. At one sixth for each edge the ratio is four thirds.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

open TSPRealTours FractionalCuts

variable [Nontrivial V] (r : V)
    (hj : Joins g univ univ) (hEv : EvenState g univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card) (hn : 4 ≤ Fintype.card V)
    (S : Finset V) (c e : V → E) (T : V → Finset E)
    (hwit : ∀ v ∈ S, ∃ (u z t : V) (a b d : E), T v = {a,b,c v} ∧
      (g a = (v,u) ∨ g a = (u,v)) ∧ (g b = (v,z) ∨ g b = (z,v)) ∧
      (g (c v) = (u,z) ∨ g (c v) = (z,u)) ∧ (g d = (v,t) ∨ g d = (t,v)) ∧
      (g (e v) = (u,t) ∨ g (e v) = (t,u)) ∧
      v ≠ u ∧ v ≠ z ∧ v ≠ t ∧ u ≠ z ∧ u ≠ t ∧ z ≠ t)
    (hsep : ∀ v ∈ S, ∀ u ∈ S, v ≠ u →
      (¬ Disjoint (border g {v}) (border g {u}) ∧ c v ∈ border g {u}) ∨
        Disjoint (T v) (insert (e u) (insert (c u) (border g {u}))))
include hj hEv h4 h6 hn hwit hsep

theorem diamond_tours {b : E → ℝ}
    (h : ∀ D : Finset E, (∑ X, cycleWeight g X * pairExcess g D X) ≤
      (∑ i ∈ univ \ D, b i) + ((S.filter fun v => Disjoint D (border g {v})).card : ℝ) / 16) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        ∑ e, (1 / 2 + b e) * c (g e).1 (g e).2 := by
  obtain ⟨Y, hy, hY⟩ := diamond_law hj hEv h4 h6 hn S c e T hwit hsep
  have hw := cycle_law hj
  refine excess_tours r hj hEv hw.1 hw.2.1 hy ?_
  exact fun D => le_of_add_le_add_right ((hY D).trans (h D))

theorem diamond_four_thirds
    (h : ∀ D : Finset E, (∑ X, cycleWeight g X * pairExcess g D X) ≤
      ((univ \ D).card : ℝ) / 6 + ((S.filter fun v => Disjoint D (border g {v})).card : ℝ) / 16) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        4 / 3 * objective c (graphPoint 4 g) := by
  have h' : ∀ D : Finset E, (∑ X, cycleWeight g X * pairExcess g D X) ≤
      (∑ _i ∈ univ \ D, (1 : ℝ) / 6) + ((S.filter fun v => Disjoint D (border g {v})).card : ℝ) / 16 := by
    intro D
    rw [sum_const, nsmul_eq_mul]
    convert h D using 1
    ring
  obtain ⟨A, _, q, l, hq, hs, hl, hcost⟩ :=
    diamond_tours r hj hEv h4 h6 hn S c e T hwit hsep (b := fun _ => 1 / 6) h'
  refine ⟨A, inferInstance, q, l, hq, hs, hl, ?_⟩
  intro d cs cz cn ct
  refine (hcost d cs cz cn ct).trans_eq ?_
  rw [graphPoint_cost _ _ _ cs, ← mul_sum]
  push_cast
  ring

omit [Fintype V] [DecidableEq E] [Nontrivial V] hj h4 h6 hn hwit hsep in
private theorem even_border (A : Finset V) : Even (border g A).card := by
  have h : ((border g A).card : ZMod 2) = 0 := by
    have h' := hEv (fun i => if i ∈ A then 1 else 0)
    rw [← h', border, ← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases h1 : (g i).1 ∈ A <;> by_cases h2 : (g i).2 ∈ A <;> simp [h1,h2]
    decide
  exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h)

/-- Each selected endpoint decreases the cost coefficient by one sixty-fourth. -/
theorem diamond_coefficients :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        ∑ i, (3 / 4 -
          ((if (g i).1 ∈ S then 1 else 0) + (if (g i).2 ∈ S then 1 else 0)) / 64) *
          c (g i).1 (g i).2 := by
  let b : E → ℝ := (fun i : E => (7 : ℝ) / 32 +
        ((if (g i).1 ∈ S then 0 else 1) + (if (g i).2 ∈ S then 0 else 1)) / 64)
  have h : ∀ D : Finset E, (∑ X, cycleWeight g X * pairExcess g D X) ≤
      (∑ i ∈ univ \ D, b i) + ((S.filter fun v => Disjoint D (border g {v})).card : ℝ) / 16 := by
    intro D
    have hm := mixed_colors hj hEv h4 (fun A h h' => ⟨h6 A h h', even_border hEv A⟩) D
    exact hm.trans (sub_le_iff_le_add.mp (switch_budget h4 h6 hn S D))
  obtain ⟨A, _, q, l, hq, hs, hl, hcost⟩ :=
    diamond_tours r hj hEv h4 h6 hn S c e T hwit hsep h
  refine ⟨A, inferInstance, q, l, hq, hs, hl, ?_⟩
  intro d cs cz cn ct
  refine (hcost d cs cz cn ct).trans_eq (sum_congr rfl fun i _ => ?_)
  dsimp only [b]
  split_ifs <;> ring

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.excess_tours
#print axioms RailBridge.Uniform.diamond_tours
#print axioms RailBridge.Uniform.diamond_four_thirds
#print axioms RailBridge.Uniform.diamond_coefficients
