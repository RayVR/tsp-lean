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

/-- A pair across a cut can replace one pair of a connected completion across the same cut. -/
theorem cut_swap [Fintype V] [DecidableEq V] {Z K : Finset (V × V)}
    (hkc : Connected id (Z ∪ K)) (z : V → Bool)
    (hz : ∀ p ∈ Z, z p.1 = z p.2) (e : V × V) (hez : z e.1 ≠ z e.2) :
    ∃ p ∈ K, z p.1 ≠ z p.2 ∧ Connected id (insert e Z ∪ K.erase p) := by
  let C : Finset (V × V) := univ.filter fun p => z p.1 = z p.2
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
    apply hez
    apply h' z _ e.1 e.2
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hz p hp
    · exact (mem_filter.mp hp).2
  obtain ⟨p, hp, hpC, hnew, _⟩ := transfer_edge (Subset.refl Z) hkc hx hn
  have hpz : z p.1 ≠ z p.2 := fun heq => hpC (mem_filter.mpr ⟨mem_univ _, heq⟩)
  exact ⟨p, hp, hpz, hnew⟩

#print axioms cut_swap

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
  obtain ⟨p, hp, hpz, hnew⟩ := cut_swap hkc z hz e hez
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
# A rank bound for all partitions

The map `h` defines a partition. In each state, `f` respects the parts and the free edges.
Give each component a different label. The label count minus one gives the number of necessary connections.
-/

namespace RailBridge
open Finset

variable {I V E : Type} [Fintype I] [Fintype V]
    {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ}

/-- The total weighted rank is at most `t` times the rank of the partition. -/
def RankBound (g : E → V × V) (S : I → Finset E) (p : I → ℝ) (t : ℝ) : Prop :=
  ∀ {α : Type} [DecidableEq α] (h : V → α) (f : I → V → α),
    (∀ i, ∀ e ∈ S i, f i (g e).1 = f i (g e).2) →
    (∀ i u v, h u = h v → f i u = f i v) →
    (∑ i, p i * (((univ.image (f i)).card - 1 : ℕ) : ℝ)) ≤
      (((univ.image h).card - 1 : ℕ) : ℝ) * t

variable [Nonempty V] [DecidableEq V]

/-- Each fiber has a vertex that can replace its label. -/
theorem RankBound.of_vertex
    (ha : ∀ (h : V → V) (f : I → V → V),
      (∀ i, ∀ e ∈ S i, f i (g e).1 = f i (g e).2) →
      (∀ i u v, h u = h v → f i u = f i v) →
      (∑ i, p i * (((univ.image (f i)).card - 1 : ℕ) : ℝ)) ≤
        (((univ.image h).card - 1 : ℕ) : ℝ) * t) :
    RankBound g S p t := by
  intro α _ h f hc hf
  let rep (a : V → α) := Function.invFun a ∘ a
  have hrep (a : V → α) (u : V) : a (rep a u) = a u := Function.apply_invFun_apply
  have heq (a : V → α) (u v : V) : rep a u = rep a v ↔ a u = a v :=
    ⟨fun e => (hrep a u).symm.trans ((congrArg a e).trans (hrep a v)),
      congrArg (Function.invFun a)⟩
  have hcard (a : V → α) : (univ.image (rep a)).card = (univ.image a).card := by
    unfold rep
    rw [← image_image]
    apply card_image_of_injOn
    rintro _ hx _ hy e
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    exact (heq a u v).mp e
  simpa only [hcard] using ha (rep h) (fun i => rep (f i))
    (fun i e he => (heq _ _ _).mpr (hc i e he))
    (fun i u v he => (heq _ _ _).mpr (hf i u v ((heq _ _ _).mp he)))

/-- A common partition controls all the state labels. -/
theorem partition_of_map {b : E → ℝ}
    (ha : ∀ (P : Finset E) (f : V → V), (∀ e ∉ P, f (g e).1 = f (g e).2) →
      ∀ h : I → V → V, (∀ i, ∀ e ∈ S i, h i (g e).1 = h i (g e).2) →
      (∀ i u v, f u = f v → h i u = h i v) →
      (∑ i, p i * (((univ.image (h i)).card - 1 : ℕ) : ℝ)) ≤ ∑ e ∈ P, b e) :
    PartitionBounds (fun _ : I => g) S p b := by
  classical
  intro P h hh
  let q : V → I → V := fun v i => h i v
  let f : V → V := fun v => Function.invFun q (q v)
  have hq (v : V) : q (f v) = q v := Function.apply_invFun_apply
  have hf (e : E) (he : e ∉ P) : f (g e).1 = f (g e).2 :=
    congrArg (Function.invFun q) (funext fun i => hh i e (Or.inr he) :
      q (g e).1 = q (g e).2)
  refine ha P f hf h (fun i e he => hh i e (Or.inl he)) ?_
  exact fun i u v huv => congrFun ((hq u).symm.trans ((congrArg q huv).trans (hq v))) i

#print axioms partition_of_map

/-- The common refinement gives one partition for all states. -/
theorem RankBound.partition (ha : RankBound g S p t) {b : E → ℝ}
    (hb : ∀ P : Finset E, ∀ f : V → V, (∀ e ∉ P, f (g e).1 = f (g e).2) →
      (((univ.image f).card - 1 : ℕ) : ℝ) * t ≤ ∑ e ∈ P, b e) :
    PartitionBounds (fun _ : I => g) S p b := by
  exact partition_of_map fun P f hf h hs hc => (ha f h hs hc).trans (hb P f hf)

#print axioms RankBound.of_vertex
#print axioms RankBound.partition

end RailBridge

namespace RailBridge
open Finset
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V] [Nonempty V]
    {g : E → V × V}

/-- The same order controls the rank for each partition. -/
theorem first_bound (S : I → Finset E) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (F : Finset (V × V)) (r : V × V → ℕ) (hc : Connected id F)
    {t : ℝ} (ht : 0 ≤ t)
    (hmiss : ∀ e ∈ F, (∑ a, if FirstMiss g (S a) F r e then p a else 0) ≤ t) :
    RankBound g S p t := by
  apply RankBound.of_vertex
  intro h f hS hf
  let Z := univ.filter fun e : V × V => h e.1 = h e.2
  obtain ⟨K, hKF, ⟨q, hq, hsize⟩, hfirst⟩ := first_forest Z F r hc
  have hz (a : I) (e : V × V) (he : e ∈ Z) : f a e.1 = f a e.2 :=
    hf a _ _ (mem_filter.mp he).2
  have hbound (a : I) :
      p a * (((univ.image (f a)).card - 1 : ℕ) : ℝ) ≤
        ∑ e ∈ K, if FirstMiss g (S a) F r e then p a else 0 := by
    have hcard := first_rank (g := g) (S a) Z F K r hfirst (f a) (hS a) (hz a)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hp a)
  refine (sum_le_sum fun i _ => hbound i).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun e he => hmiss e (hKF he)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : (univ.image q).card ≤ (univ.image h).card := by
    have heq : q = (q ∘ Function.invFun h) ∘ h := by
      funext u
      exact hq (u, Function.invFun h (h u)) (mem_filter.mpr
        ⟨mem_univ _, Function.apply_invFun_apply.symm⟩)
    exact (congrArg (fun a => (univ.image a).card) heq).le.trans
      (by rw [← image_image]; exact card_image_le)
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show K.card ≤ (univ.image h).card - 1 by omega)) ht

#print axioms first_bound

end RailBridge
