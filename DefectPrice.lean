import AnchorRank
import PairFold

/-!
# Components of a graph after identification of equal labels

The minimum number of new pairs for connectivity is the number of components minus one.
-/

namespace RailBridge
open Finset
variable {V E I : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]

noncomputable def defect (g : E → V × V) (S : Finset E) (h : V → V) : ℝ :=
  fee id (fun _ => 1) (S.image g ∪ univ.filter fun e : V × V => h e.1 = h e.2)

end RailBridge

/-!
# Rank bounds and partition defect

Each partition gives a vertex map.
The unit fee for each state is equal to the maximum number of components minus one.
-/

namespace RailBridge
open Finset
variable {V E I : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]

/-- A rank bound is the same as the defect bound on all vertex maps. -/
theorem rank_iff_defect {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    RankBound g S p t ↔
    ∀ h : V → V, (∑ i, p i * defect g (S i) h) ≤ (((univ.image h).card - 1 : ℕ) : ℝ) * t := by
  constructor
  · intro hr h
    choose f hf hdef using fun i =>
      unit_labels ((S i).image g ∪ univ.filter fun e : V × V => h e.1 = h e.2)
    simp_rw [defect, hdef]
    exact hr h f
      (fun i e he => hf i (g e) (mem_union_left _ (mem_image_of_mem g he)))
      (fun i u v huv => hf i (u, v) (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, huv⟩)))
  · intro hd
    apply RankBound.of_vertex
    intro h f hS hf
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)) (hd h)
    refine label_cost (f i) fun e he => ?_
    rcases mem_union.mp he with he | he
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      exact hS i a ha
    · exact hf i e.1 e.2 (mem_filter.mp he).2

variable [Fintype E] [DecidableEq E]
open Paired

omit [DecidableEq E] in
/-- The color rank bound is the same as the total defect bound on all vertex maps. -/
theorem color_iff_defect {g : E → V × V} {x : I → E → Bool} {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    ColorRank g p x ↔
    ∀ h : V → V, (∑ i, p i * ∑ b, defect g (color (x i) b) h) ≤
      (((univ.image h).card - 1 : ℕ) : ℝ) * (1/3) := by
  rw [ColorRank, rank_iff_defect (fun i : I × Bool => hp i.1)]
  simp only [Fintype.sum_prod_type, mul_sum]

#print axioms rank_iff_defect
#print axioms color_iff_defect

end RailBridge

/-!
# Price test for color rank

A parity mixture with `ColorRank` gives one parity assignment for each price of zero or more.
The defect sum of this assignment is not more than the price limit.
The opposite direction uses `load_distribution`.
-/

namespace RailBridge
open Finset
variable {V E I : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]
variable [Fintype E] [DecidableEq E]
open Paired

/-- A parity mixture with `ColorRank` is equivalent to the price test on prices of zero or more. -/
theorem color_price_iff (g : E → V × V) :
    (∀ w : (V → V) → ℝ, (∀ h, 0 ≤ w h) →
      ∃ x : E → Bool, Parity g x ∧
        (∑ h, (∑ b, defect g (color x b) h) * w h) ≤
          ∑ h, ((((univ.image h).card - 1 : ℕ) : ℝ) * (1/3)) * w h) ↔
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (x : A → E → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Parity g (x i)) ∧ ColorRank g p x := by
  classical
  constructor
  · intro hprice
    let A := {x : E → Bool // Parity g x}
    let L : A → (V → V) → ℝ := fun a h => ∑ b, defect g (color a.val b) h
    let B : (V → V) → ℝ := fun h => (((univ.image h).card - 1 : ℕ) : ℝ) * (1/3)
    have hload (w : (V → V) → ℝ) (hw : ∀ h, 0 ≤ w h) :
        ∃ a : A, ∑ h, L a h * w h ≤ ∑ h, B h * w h := by
      obtain ⟨x, hx, hle⟩ := hprice w hw
      exact ⟨⟨x, hx⟩, hle⟩
    obtain ⟨p, hp, hp1, hL⟩ := load_distribution (b := B) L hload
    exact ⟨A, inferInstance, p, Subtype.val, hp, hp1, fun a => a.property, (color_iff_defect hp).mpr hL⟩
  · rintro ⟨A, _, p, x, hp, hp1, hpar, hrank⟩ w hw
    have hdef := (color_iff_defect hp).mp hrank
    let c : A → ℝ := fun i => ∑ h, (∑ b, defect g (color (x i) b) h) * w h
    have hne : (univ : Finset A).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hp1
      exact zero_ne_one hp1
    obtain ⟨i, _, hi⟩ := exists_min_image univ c hne
    refine ⟨x i, hpar i, ?_⟩
    calc
      c i = ∑ j, p j * c i := by rw [← sum_mul, hp1, one_mul]
      _ ≤ ∑ j, p j * c j :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hp j)
      _ = ∑ h, (∑ j, p j * ∑ b, defect g (color (x j) b) h) * w h := by
        simp only [c, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun h _ => sum_congr rfl fun j _ =>
          sum_congr rfl fun b _ => by ring
      _ ≤ ∑ h, ((((univ.image h).card - 1 : ℕ) : ℝ) * (1/3)) * w h :=
        sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hdef h) (hw h)

#print axioms color_price_iff

end RailBridge
