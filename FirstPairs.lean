import JoinRank
import JointFee

/-!
# The first pair across each cut

Order a connected set of pairs by a natural number.
Ties are permitted. A first pair across a cut has minimum rank on that cut.
-/

namespace RailBridge
open Finset

variable {V : Type}

/-- The pair has minimum rank in the set of pairs across the cut. -/
def FirstAcross (F : Finset (V × V)) (r : V × V → ℕ) (z : V → Bool) (e : V × V) : Prop :=
  z e.1 ≠ z e.2 ∧ ∀ d ∈ F, z d.1 ≠ z d.2 → r e ≤ r d

/-- The color contains no edge of a cut with this pair in first position. -/
def FirstMiss {E : Type} (g : E → V × V) (S : Finset E)
    (F : Finset (V × V)) (r : V × V → ℕ) (e : V × V) : Prop :=
  ∃ z : V → Bool, (∀ b ∈ S, z (g b).1 = z (g b).2) ∧ FirstAcross F r z e

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- One small set of pairs contains a first pair for each cut that has no edge in `Z`. -/
theorem first_forest (Z F : Finset (V × V)) (r : V × V → ℕ)
    (hc : Connected id F) :
    ∃ K ⊆ F, (∃ h : V → V, (∀ e ∈ Z, h e.1 = h e.2) ∧ K.card + 1 ≤ (univ.image h).card) ∧
      ∀ z : V → Bool, (∀ e ∈ Z, z e.1 = z e.2) → (∃ i j, z i ≠ z j) →
        ∃ e ∈ K, FirstAcross F r z e := by
  classical
  have hZF : Connected id (Z ∪ F) := connected_mono hc subset_union_right
  obtain ⟨D, hD, hconn, h, hh, hd⟩ := cutFee_small_completion (ends := id) Z F hZF
  let Q := F.powerset.filter fun K => Connected id (Z ∪ K) ∧ K.card ≤ D.card
  have hne : Q.Nonempty :=
    ⟨D, mem_filter.mpr ⟨mem_powerset.mpr (hD.trans sdiff_subset), hconn, le_rfl⟩⟩
  obtain ⟨K, hk, hmin⟩ := exists_min_image Q (fun K => ∑ e ∈ K, r e) hne
  obtain ⟨hKF, hkc, hcard⟩ := mem_filter.mp hk
  have hsub := mem_powerset.mp hKF
  refine ⟨K, hsub, ⟨h, hh, by omega⟩, ?_⟩
  rintro z hz ⟨i, j, hij⟩
  let C : Finset (V × V) := univ.filter fun p => z p.1 = z p.2
  let A := F.filter fun p => z p.1 ≠ z p.2
  have ha : A.Nonempty := by
    by_contra hn
    exact hij (hc z (fun p hp => by
      by_contra hne'
      exact hn ⟨p, mem_filter.mpr ⟨hp, hne'⟩⟩) i j)
  obtain ⟨e, he, hemin⟩ := exists_min_image A r ha
  obtain ⟨heF, hez⟩ := mem_filter.mp he
  by_cases heK : e ∈ K
  · exact ⟨e, heK, hez, fun d hF hdz => hemin d (mem_filter.mpr ⟨hF, hdz⟩)⟩
  have hx : Connected id ((insert e Z) ∪ C) := by
    intro y hy u v
    have hyz (a b : V) (hab : z a = z b) : y a = y b :=
      hy (a,b) (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hab⟩))
    have heq : y e.1 = y e.2 := hy e (mem_union_left _ (mem_insert_self e Z))
    have hb (a : V) : y a = y e.1 := by
      by_cases h : z a = z e.1
      · exact hyz _ _ h
      have hh' : z a = z e.2 := by
        revert h hez
        cases z a <;> cases z e.1 <;> cases z e.2 <;> decide
      exact (hyz _ _ hh').trans heq.symm
    exact (hb u).trans (hb v).symm
  have hn : ¬ Connected id (Z ∪ C) := by
    intro h'
    apply hij
    apply h' z _ i j
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hz p hp
    · exact (mem_filter.mp hp).2
  obtain ⟨p, hp, hpC, hnew, _⟩ := transfer_edge (Subset.refl Z) hkc hx hn
  have hpz : z p.1 ≠ z p.2 := fun heq => hpC (mem_filter.mpr ⟨mem_univ _, heq⟩)
  have hf : insert e (K.erase p) ∈ Q := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heF (erase_subset _ _ |>.trans hsub)), ?_, ?_⟩
    · simpa only [insert_union, union_insert] using hnew
    · rw [card_insert_of_not_mem (fun hi => heK (mem_of_mem_erase hi)), card_erase_add_one hp]
      exact hcard
  have hle := hmin _ hf
  rw [sum_insert (fun hi => heK (mem_of_mem_erase hi))] at hle
  have heq := add_sum_erase K r hp
  exact ⟨p, hp, hpz, fun d hd hzd =>
    (show r p ≤ r e by omega).trans (hemin d (mem_filter.mpr ⟨hd, hzd⟩))⟩

#print axioms first_forest

end RailBridge

/-!
# Rank bound from `FirstMiss` pairs

A cut that is constant on `Z` and `S`, but not on `V`, has a `FirstMiss` pair in `K`.
The `connected_rank_on` theorem then gives the rank bound.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] {g : E → V × V}

omit [Fintype V] in
open scoped Classical in
private theorem first_miss_connected (S : Finset E) (Z F K : Finset (V × V)) (r : V × V → ℕ)
    (hk : ∀ z : V → Bool, (∀ e ∈ Z, z e.1 = z e.2) → (∃ i j, z i ≠ z j) →
      ∃ e ∈ K, FirstAcross F r z e) :
    Connected id ((Z ∪ S.image g) ∪ K.filter fun e => FirstMiss g S F r e) := by
  intro z hz i j
  by_contra hij
  have hZ : ∀ e ∈ Z, z e.1 = z e.2 :=
    fun e he => hz e (mem_union_left _ (mem_union_left _ he))
  have hS : ∀ b ∈ S, z (g b).1 = z (g b).2 :=
    fun b hb => hz (g b) (mem_union_left _ (mem_union_right _ (mem_image_of_mem g hb)))
  obtain ⟨e, heK, heFirst⟩ := hk z hZ ⟨i, j, hij⟩
  have heMem : e ∈ K.filter fun e => FirstMiss g S F r e :=
    mem_filter.mpr ⟨heK, ⟨z, hS, heFirst⟩⟩
  exact heFirst.1 (hz e (mem_union_right _ heMem))

open scoped Classical in
theorem first_rank (S : Finset E) (Z F K : Finset (V × V)) (r : V × V → ℕ)
    (hk : ∀ z : V → Bool, (∀ e ∈ Z, z e.1 = z e.2) → (∃ i j, z i ≠ z j) →
       ∃ e ∈ K, FirstAcross F r z e)
    (f : V → V) (hS : ∀ b ∈ S, f (g b).1 = f (g b).2)
    (hZ : ∀ e ∈ Z, f e.1 = f e.2) :
    (univ.image f).card - 1 ≤ (K.filter fun e => FirstMiss g S F r e).card := by
  have hconn := first_miss_connected (g := g) S Z F K r hk
  have hrank :
      (univ.image f).card - 1 ≤ ((K.filter fun e => FirstMiss g S F r e) ∩ univ).card := by
    apply connected_rank_on (ends := id) (S := Z ∪ S.image g)
      (F := K.filter fun e => FirstMiss g S F r e) (P := univ) hconn f
    intro e he
    rcases he with he | he
    · rcases mem_union.mp he with he | he
      · exact hZ e he
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp he
        exact hS b hb
    · exact False.elim (he (mem_univ e))
  simpa only [inter_univ] using hrank

#print axioms first_rank

end RailBridge

/-!
# Probability of the first pair on a cut

The test includes all pairs of lower rank as free edges.
One fixed choice of the ranks works for all partitions.
-/

namespace RailBridge
open Finset
open scoped Classical

variable {V E Ω : Type} [Fintype V] [Fintype E] [Fintype Ω]
    [DecidableEq V] [DecidableEq E] [Nonempty V] {g : E → V × V}

/-- The bound holds for arbitrary edge sets and nonnegative weights. -/
theorem first_partition (S : Ω → Finset E) (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (F : Finset (V × V)) (r : V × V → ℕ) (hc : Connected id F)
    {t : ℝ} (ht : 0 ≤ t)
    (hmiss : ∀ e ∈ F, (∑ a, if FirstMiss g (S a) F r e then p a else 0) ≤ t)
    {b : E → ℝ}
    (hb : ∀ P : Finset E, ∀ f : V → V, (∀ e ∉ P, f (g e).1 = f (g e).2) →
      (((univ.image f).card - 1 : ℕ) : ℝ) * t ≤ ∑ e ∈ P, b e) :
    PartitionBounds (fun _ : Ω => g) S p b := by
  intro P f hf
  let Z := (univ \ P).image g
  obtain ⟨K, hKF, ⟨q, hq, hsize⟩, hfirst⟩ := first_forest Z F r hc
  have hz (a : Ω) (e : V × V) (he : e ∈ Z) : f a e.1 = f a e.2 := by
    obtain ⟨e, heP, rfl⟩ := mem_image.mp he
    exact hf a e (Or.inr (mem_sdiff.mp heP).2)
  have hbound (a : Ω) :
      p a * (((univ.image (f a)).card - 1 : ℕ) : ℝ) ≤
        ∑ e ∈ K, if FirstMiss g (S a) F r e then p a else 0 := by
    have hcard := first_rank (g := g) (S a) Z F K r hfirst (f a)
      (fun e he => hf a e (Or.inl he)) (hz a)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hp a)
  refine (sum_le_sum fun i _ => hbound i).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun e he => hmiss e (hKF he)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hzq (e : E) (he : e ∉ P) : q (g e).1 = q (g e).2 :=
    hq _ (mem_image.mpr ⟨e, mem_sdiff.mpr ⟨mem_univ e, he⟩, rfl⟩)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ht) (hb P q hzq)
  exact_mod_cast (show K.card ≤ (univ.image q).card - 1 by omega)

#print axioms first_partition

end RailBridge
