import ShoreRoot
import PortJunction
import RankSplice
import PairFold

/-!
# Rank bounds at an edge cut

The active ports are the cut edges of one color.
If this color has no active port, the root is isolated.
-/

namespace RailBridge.Seam
open Finset Paired TwoPort CutParityLaw

variable {L R E F I P : Type}

/-- All active ports have the same label in this test. -/
def ActiveRank [Fintype L] [Fintype I] (a : E → L × L) (u : P → L)
    (X : I → Finset E) (K : I → Finset P) (p : I → ℝ) (t : ℝ) : Prop :=
  RankBound (Sum.elim a (Prod.map u u))
    (fun i => (X i).disjSum (K i ×ˢ K i)) p t

/-- The union connects all active ports. -/
def Linked (a : E → L × L) (u : P → L) (b : F → R × R) (v : P → R)
    (S : Finset E) (T : Finset F) (K : Finset P) : Prop :=
  ∀ (z : L → Bool) (w : R → Bool),
    (∀ e ∈ S, z (a e).1 = z (a e).2) →
    (∀ e ∈ T, w (b e).1 = w (b e).2) →
    (∀ k ∈ K, z (u k) = w (v k)) →
    ∀ i ∈ K, ∀ j ∈ K, z (u i) = z (u j)

end RailBridge.Seam

/-!
# Active rank from root isolation

Add an isolated root label to the partition.
Each state with no active port adds its weight to the sum.
-/

namespace RailBridge.Seam
open Finset Paired TwoPort CutParityLaw

private theorem image_elim_option {L α : Type} [Fintype L] [DecidableEq α]
    (g : L → α) (y : Option α) :
    (univ : Finset (Option L)).image (Option.elim' y (some ∘ g)) =
      insert y ((univ.image g).image some) := by
  rw [image_image]
  ext x
  simp [Option.exists, eq_comm]

private theorem rank_elim_none {L α : Type} [Fintype L] [Nonempty L] [DecidableEq α]
    (g : L → α) :
    ((((univ : Finset (Option L)).image (Option.elim' none (some ∘ g))).card - 1 : ℕ) : ℝ) =
      (((univ.image g).card - 1 : ℕ) : ℝ) + 1 := by
  rw [image_elim_option, card_insert_of_not_mem (by simp),
    card_image_of_injective _ (Option.some_injective α)]
  have hpos : 0 < (univ.image g).card := card_pos.mpr (univ_nonempty.image g)
  exact_mod_cast (show (univ.image g).card + 1 - 1 = (univ.image g).card - 1 + 1 by omega)

private theorem rank_elim_some {L α : Type} [Fintype L] [DecidableEq α]
    (g : L → α) (v : L) :
    ((((univ : Finset (Option L)).image (Option.elim' (some (g v)) (some ∘ g))).card - 1 : ℕ) : ℝ) =
      (((univ.image g).card - 1 : ℕ) : ℝ) := by
  have hmem : some (g v) ∈ (univ.image g).image some :=
    mem_image_of_mem some (mem_image_of_mem g (mem_univ v))
  rw [image_elim_option, insert_eq_of_mem hmem,
    card_image_of_injective _ (Option.some_injective α)]

variable {L E I P : Type} [Fintype L] [Nonempty L] [Fintype I] [DecidableEq P]

/-- An isolation weight of `t` or more gives the active rank bound. -/
theorem active_of_isolation {a : E → L × L} {u : P → L}
    {X : I → Finset E} {K : I → Finset P} {p : I → ℝ} {t : ℝ}
    (hr : RankBound (close a u) (fun i => (X i).disjSum (K i)) p t)
    (hiso : t ≤ ∑ i, if K i = ∅ then p i else 0) :
    ActiveRank a u X K p t := by
  intro α _ h f hc hf
  let root (i : I) : Option α :=
    if hK : K i = ∅ then none else some (f i (u (nonempty_iff_ne_empty.mpr hK).choose))
  let H : Option L → Option α := Option.elim' none (some ∘ h)
  let F (i : I) : Option L → Option α := Option.elim' (root i) (some ∘ f i)
  have hbound := hr H F ?_ ?_
  · have hF (i : I) :
        p i * (((univ.image (F i)).card - 1 : ℕ) : ℝ) =
          p i * (((univ.image (f i)).card - 1 : ℕ) : ℝ) + (if K i = ∅ then p i else 0) := by
      by_cases hK : K i = ∅
      · have hFi : F i = Option.elim' none (some ∘ f i) := by simp [F, root, hK]
        rw [hFi, rank_elim_none (f i), if_pos hK]
        ring
      · have hFi : F i = Option.elim'
            (some (f i (u (nonempty_iff_ne_empty.mpr hK).choose))) (some ∘ f i) := by
          simp [F, root, hK]
        rw [hFi, rank_elim_some (f i), if_neg hK, add_zero]
    simp_rw [hF] at hbound
    rw [sum_add_distrib, rank_elim_none h] at hbound
    linarith
  · intro i e he
    rcases e with x | q
    · have hx : x ∈ X i := by simpa using he
      have hxe := hc i (.inl x) (by simpa using hx)
      simpa [F, close] using hxe
    · have hq : q ∈ K i := by simpa using he
      have hne : K i ≠ ∅ := nonempty_iff_ne_empty.mp ⟨q, hq⟩
      have hq₀ : (nonempty_iff_ne_empty.mpr hne).choose ∈ K i :=
        (nonempty_iff_ne_empty.mpr hne).choose_spec
      have hqe := hc i (.inr (q, (nonempty_iff_ne_empty.mpr hne).choose))
        (by simp [hq, hq₀])
      simpa [F, root, hne, close] using hqe
  · intro i x y hxy
    cases x <;> cases y
    · rfl
    · simp [H] at hxy
    · simp [H] at hxy
    · simp only [H, F, Option.elim'_some, Function.comp_apply, Option.some.injEq] at hxy ⊢
      exact hf i _ _ hxy

#print axioms active_of_isolation

end RailBridge.Seam

/-!
# Rank bound across an active cut

The left `ActiveRank` bound and the right `close` bound give the `junction` bound.
The `Linked` condition supplies paths between the active ports on the left.
-/

namespace RailBridge.Seam
open Finset Paired TwoPort CutParityLaw

variable {L R E F I P : Type} [Fintype L] [Nonempty L] [Fintype R] [Fintype I]

/-- `ActiveRank`, `close`, and `Linked` give the `junction` rank bound. -/
theorem splice_active {a : E → L × L} {u : P → L} {b : F → R × R} {v : P → R}
    {X : I → Finset E} {Y : I → Finset F} {K : I → Finset P} {p : I → ℝ} {t : ℝ}
    (ha : ActiveRank a u X K p t)
    (hb : RankBound (close b v) (fun i => (Y i).disjSum (K i)) p t)
    (hc : ∀ i, Linked a u b v (X i) (Y i) (K i)) :
    RankBound (junction a u b v) (fun i => combine (X i) (Y i) (K i)) p t := by
  obtain ⟨x₀⟩ := ‹Nonempty L›
  refine ha.splice Sum.inl (Option.elim' (.inl x₀) .inr) ?_ ⟨x₀, none, rfl⟩ hb ?_ ?_
  · rintro (x | y)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨some y, rfl⟩
  · intro i z hz e he
    rcases e with e | ⟨k₁, k₂⟩
    · exact hz (.inl e) (by simpa [combine] using he)
    · have hk : k₁ ∈ K i ∧ k₂ ∈ K i := by simpa using he
      exact hc i (fun x => z (.inl x)) (fun y => z (.inr y))
        (fun d hd => hz (.inl d) (by simp [combine, hd]))
        (fun d hd => hz (.inr (.inl d)) (by simp [combine, hd]))
        (fun k hk => hz (.inr (.inr k)) (by simp [combine, hk]))
        k₁ hk.1 k₂ hk.2
  · intro i z hz hL e he
    rcases e with e | k
    · exact hz (.inr (.inl e)) (by simpa [combine] using he)
    · exact (hz (.inr (.inr k)) (by simpa [combine] using he)).symm.trans (hL (u k) x₀)

#print axioms splice_active

end RailBridge.Seam

/-!
# Parity at an edge cut

Two closed shores with the same active ports give an `EvenState` on the junction.
If a closed shore has a maximum of three active ports, all active ports have the same label.
-/

namespace RailBridge.Seam
open Finset Paired TwoPort CutParityLaw

variable {L R E F P : Type} {a : E → L × L} {u : P → L} {b : F → R × R} {v : P → R}
    {S : Finset E} {T : Finset F} {K : Finset P}

/-- Two closed shores with `EvenState` and the same active ports give `EvenState` on the junction. -/
theorem junction_even (ha : EvenState (close a u) (S.disjSum K))
    (hb : EvenState (close b v) (T.disjSum K)) :
    EvenState (junction a u b v) (combine S T K) := by
  intro f
  have hl := ha (Option.elim' 0 (f ∘ Sum.inl))
  have hr := hb (Option.elim' 0 (f ∘ Sum.inr))
  simp [close] at hl hr
  simp [combine, junction]
  rw [sum_add_distrib (s := K), ← add_assoc, add_add_add_comm, hl, hr, zero_add]

private theorem active_even (ha : EvenState (close a u) (S.disjSum K))
    {z : L → Bool} (hz : ∀ e ∈ S, z (a e).1 = z (a e).2) (c : Bool) :
    2 ∣ (K.filter fun k => z (u k) = c).card := by
  have h := ha (Option.elim' 0 fun x => if z x = c then 1 else 0)
  simp [close] at h
  have hS : (∑ e ∈ S, ((if z (a e).1 = c then (1 : ZMod 2) else 0) +
      if z (a e).2 = c then 1 else 0)) = 0 :=
    sum_eq_zero fun e he => by rw [hz e he, CharTwo.add_self_eq_zero]
  rw [hS, zero_add] at h
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp h

/-- A closed shore with `EvenState` and a maximum of three active ports gives `Linked`. -/
theorem linked_small (ha : EvenState (close a u) (S.disjSum K)) (hk : K.card ≤ 3) :
    Linked a u b v S T K := by
  intro z _ hz _ _ i hi j hj
  by_contra hij
  have hle (k : P) (hm : k ∈ K) : 2 ≤ (K.filter fun m => z (u m) = z (u k)).card :=
    Nat.le_of_dvd (card_pos.mpr ⟨k, mem_filter.mpr ⟨hm, rfl⟩⟩) (active_even ha hz (z (u k)))
  have hbool : ∀ x y w : Bool, y ≠ w → (x = w ↔ ¬ x = y) := by decide
  have hsum : (K.filter fun m => z (u m) = z (u i)).card +
      (K.filter fun m => z (u m) = z (u j)).card = K.card := by
    have hnot : (K.filter fun m => z (u m) = z (u j)) =
        K.filter fun m => ¬ z (u m) = z (u i) :=
      filter_congr fun m _ => hbool (z (u m)) (z (u i)) (z (u j)) hij
    rw [hnot, filter_card_add_filter_neg_card_eq_card]
  have := hle i hi
  have := hle j hj
  omega

#print axioms Seam.junction_even
#print axioms linked_small

end RailBridge.Seam

/-!
# Two rank tests with a root

The edge cut can have more than four edges.
If a color uses at most three cut edges, parity supplies all the necessary connections for this color.
-/

namespace RailBridge.Seam
open Finset Paired TwoPort CutParityLaw

variable {L R E F P I : Type} [Fintype L] [Fintype R] [Fintype E] [Fintype F]
    [Fintype P] [Fintype I] {a : E → L × L} {u : P → L} {b : F → R × R} {v : P → R}
    {p : I → ℝ}

private lemma color_elim (x : E → Bool) (y : F → Bool) (c : Bool) :
    color (Sum.elim x y) c = (color x c).disjSum (color y c) := by
  ext (e|f) <;> simp [color]

/-- Two closed laws with the same boundary bits use the root budget one time. -/
theorem close_rank [DecidableEq P] [Nonempty L]
    (X : I → E → Bool) (Y : I → F → Bool) (M : I → P → Bool)
    (ha : ColorRank (close a u) p (fun i => Sum.elim (X i) (M i)))
    (hb : ColorRank (close b v) p (fun i => Sum.elim (Y i) (M i)))
    (hx : ∀ i c, EvenState (close a u) (color (Sum.elim (X i) (M i)) c))
    (hy : ∀ i c, EvenState (close b v) (color (Sum.elim (Y i) (M i)) c))
    (hiso : 1/3 ≤ ∑ i : I × Bool, if color (M i.1) i.2 = ∅ then p i.1 else 0)
    (hc : ∀ i c, 4 ≤ (color (M i) c).card →
      Linked a u b v (color (X i) c) (color (Y i) c) (color (M i) c)) :
    (∀ i c, EvenState (junction a u b v) (color (Sum.elim (X i) (Sum.elim (Y i) (M i))) c)) ∧
    ColorRank (junction a u b v) p (fun i => Sum.elim (X i) (Sum.elim (Y i) (M i))) := by
  simp only [ColorRank] at ha hb ⊢
  simp only [color_elim] at ha hb hx hy ⊢
  constructor
  · intro i c
    exact Seam.junction_even (hx i c) (hy i c)
  · intro α _ l f hS hf
    refine splice_active (active_of_isolation ha hiso) hb ?_ l f hS hf
    intro i
    by_cases h : 4 ≤ (color (M i.1) i.2).card
    · exact hc i.1 i.2 h
    · exact linked_small (hx i.1 i.2) (by omega)

#print axioms close_rank

end RailBridge.Seam
