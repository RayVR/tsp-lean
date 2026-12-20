import FirstPairs
import AnchorAverage
import SubsetLayers

/-!
# Unit fee decrease from one new pair

A map gives a label to each vertex and is constant on `X`.
If a new pair has two different labels, the unit fee decreases by one or more.
-/

namespace RailBridge
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- One new pair does not increase the unit fee.
If the pair has different labels, the unit fee decreases by one or more. -/
theorem unit_gain {X : Finset (V × V)} (l : V → V)
    (hl : ∀ e ∈ X, l e.1 = l e.2) (e : V × V) :
    (if l e.1 = l e.2 then (0:ℝ) else 1) ≤
      fee id (fun _ => 1) X - fee id (fun _ => 1) (insert e X) := by
  have hall : Connected (id : V × V → V × V) univ :=
    fun f hf i j => hf (i, j) (mem_univ _)
  obtain ⟨F, hF, hfee⟩ :=
    fee_attained (ends := id) (w := fun _ => (1 : ℝ)) (X := X) hall
  split_ifs with he
  · have hFe : Connected id (insert e X ∪ F) :=
      connected_mono hF (union_subset_union_left (subset_insert e X))
    have hle := fee_le (ends := id) (w := fun _ => (1 : ℝ)) hall hFe
    linarith
  · let z : V → Bool := fun v => decide (l v = l e.1)
    have hz (p : V × V) (hp : p ∈ X) : z p.1 = z p.2 := by
      simp [z, hl p hp]
    have hez : z e.1 ≠ z e.2 := by
      simp [z, Ne.symm he]
    obtain ⟨p, hp, _, hnew⟩ := cut_swap hF z hz e hez
    have hle : fee id (fun _ => 1) (insert e X) ≤ ∑ _ ∈ F.erase p, (1 : ℝ) :=
      fee_le (ends := id) (w := fun _ => (1 : ℝ)) hall hnew
    have hsum : (∑ _ ∈ F.erase p, (1 : ℝ)) + 1 = ∑ _ ∈ F, (1 : ℝ) :=
      F.sum_erase_add (fun _ => (1 : ℝ)) hp
    linarith

#print axioms unit_gain

end RailBridge

/-!
# Sum of unit fee changes from a density condition

A small set of pairs connects the graph and gives a label map on the vertices.
This map is constant on the free pairs in `X ∪ T.image g`.
The density condition then gives a minimum value for the sum of unit fee changes in `s \ T`.
-/

namespace RailBridge
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
variable [Nonempty V]

omit [Nonempty V] in
theorem label_cost {X : Finset (V × V)} (l : V → V) (hl : ∀ e ∈ X, l e.1 = l e.2) :
    (((univ.image l).card - 1 : ℕ) : ℝ) ≤ fee id (fun _ => 1) X := by
  have hall : Connected (id : V × V → V × V) univ := fun _ hf i j => hf (i,j) (mem_univ _)
  obtain ⟨F, hc, he⟩ := fee_attained (X := X) (w := fun _ => (1:ℝ)) hall
  have h := connected_rank hc l hl
  rw [he, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h

/-- A component label map attains the unit completion price. -/
theorem unit_labels (Z : Finset (V × V)) :
    ∃ l : V → V, (∀ e ∈ Z, l e.1 = l e.2) ∧
      fee id (fun _ => 1) Z = (((univ.image l).card - 1 : ℕ) : ℝ) := by
  have hall : Connected (id : V × V → V × V) univ :=
    fun f hf i j => hf (i, j) (mem_univ _)
  obtain ⟨K, _, hKconn, l, hl, hcard⟩ :=
    cutFee_small_completion (ends := id) Z univ (connected_mono hall subset_union_right)
  have hfee : fee id (fun _ => 1) Z ≤ (((univ.image l).card - 1 : ℕ) : ℝ) := by
    have hle := fee_le (ends := id) (w := fun _ => (1 : ℝ)) hall hKconn
    simp only [sum_const, nsmul_eq_mul, mul_one] at hle
    exact hle.trans (by exact_mod_cast (show K.card ≤ (univ.image l).card - 1 by omega))
  exact ⟨l, hl, le_antisymm hfee (label_cost l hl)⟩

#print axioms RailBridge.unit_labels

/-- The density condition gives a lower bound for the total decrease in the unit fee. -/
theorem density_gain (g : E → V × V) (s : Finset E) (X : Finset (V × V))
    (d : ℕ) (b : ℝ)
    (h : ∀ l : V → V, (∀ e ∈ X, l e.1 = l e.2) →
      (d:ℝ) * ((((univ.image l).card - 1 : ℕ) : ℝ) - b) ≤
        ((s.filter fun e => l (g e).1 ≠ l (g e).2).card : ℝ))
    (T : Finset E) :
    (d:ℝ) * (fee id (fun _ => 1) (X ∪ T.image g) - b) ≤
      ∑ i ∈ s \ T, (fee id (fun _ => 1) (X ∪ T.image g) -
        fee id (fun _ => 1) (X ∪ (insert i T).image g)) := by
  let Z : Finset (V × V) := X ∪ T.image g
  obtain ⟨l, hl, he⟩ := unit_labels Z
  have h1 : (d : ℝ) * (fee id (fun _ => 1) Z - b) ≤
      (d : ℝ) * ((((univ.image l).card - 1 : ℕ) : ℝ) - b) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right he.le b) (Nat.cast_nonneg d)
  have h2 := h l fun e he => hl e (mem_union_left _ he)
  have hfilt : (s.filter fun e => l (g e).1 ≠ l (g e).2) =
      (s \ T).filter fun e => l (g e).1 ≠ l (g e).2 := by
    ext i
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun ⟨hi, hne⟩ =>
        ⟨⟨hi, fun hiT => hne (hl (g i) (mem_union_right _ (mem_image_of_mem g hiT)))⟩, hne⟩,
      fun ⟨⟨hi, _⟩, hne⟩ => ⟨hi, hne⟩⟩
  have hsum : ((s.filter fun e => l (g e).1 ≠ l (g e).2).card : ℝ) =
      ∑ i ∈ s \ T, if l (g i).1 = l (g i).2 then (0 : ℝ) else 1 := by
    rw [hfilt, ← mul_one (((s \ T).filter _).card : ℝ), ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hli : l (g i).1 = l (g i).2 <;> simp [hli]
  have h3 : (∑ i ∈ s \ T, if l (g i).1 = l (g i).2 then (0 : ℝ) else 1) ≤
      ∑ i ∈ s \ T, (fee id (fun _ => 1) Z - fee id (fun _ => 1) (X ∪ (insert i T).image g)) := by
    refine sum_le_sum fun i _ => ?_
    have hins : X ∪ (insert i T).image g = insert (g i) Z := by
      simp [Z, image_insert, union_insert]
    rw [hins]
    exact unit_gain l hl (g i)
  exact (h1.trans h2).trans (hsum.le.trans h3)

#print axioms density_gain

end RailBridge

/-!
# Independent choices of an endpoint

For each edge, connect a specified vertex to one of its two ends with equal probability.
A density bound for each partition gives a bound on the mean number of components minus one.
-/

namespace RailBridge
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
variable [Nonempty V]

/-- Each subset gives a choice of ends on all edges in `s`. -/
theorem anchor_rank (g : E → V × V) (a : E → V) (s : Finset E) (X : Finset (V × V))
    (d : ℕ) (b : ℝ) (hd : d ≤ s.card)
    (h : ∀ l : V → V, (∀ e ∈ X, l e.1 = l e.2) →
      (d:ℝ) * ((((univ.image l).card - 1 : ℕ) : ℝ) - b) ≤
        ((s.filter fun e => l (g e).1 ≠ l (g e).2).card : ℝ))
    (f : Finset E → V → V)
    (hf : ∀ T ∈ s.powerset, ∀ e ∈ X, f T e.1 = f T e.2)
    (ha : ∀ T ∈ s.powerset, ∀ e ∈ s, f T (a e) =
      f T (if e ∈ T then (g e).1 else (g e).2)) :
    (∑ T ∈ s.powerset, (((univ.image (f T)).card - 1 : ℕ) : ℝ)) ≤
      2 ^ s.card * b + 2 ^ (s.card - d) * (fee id (fun _ => 1) X - b) := by
  have hc := anchor_average (fun _ => 1) g a s X
  refine le_trans (le_trans (sum_le_sum fun T hT => ?_) hc) ?_
  · apply label_cost (f T)
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hf T hT p hp
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hp
      exact ha T hT e he
  let r := fun T : Finset E => fee id (fun _ => 1) (X ∪ T.image g)
  have hm (T) (_ : T ⊆ s) (i) (_ : i ∈ s \ T) : r (insert i T) ≤ r T := by
    have hstep := unit_gain (X := X ∪ T.image g) (fun _ => (g i).1) (fun _ _ => rfl) (g i)
    rw [if_pos rfl] at hstep
    simpa only [r, image_insert, union_insert] using sub_nonneg.mp hstep
  have hr : r ∅ = fee id (fun _ => 1) X := by simp [r]
  rw [← hr]
  exact SubsetLayers.fair_subset s d r b hd hm (fun T _ => density_gain g s X d b h T)

#print axioms label_cost
#print axioms anchor_rank

end RailBridge
