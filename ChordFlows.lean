import FlowRank
import ChordGrowth
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Three complementary colorings from an Euler circuit

Two binary coordinates of an edge label give two flows. Their sum gives the third flow.
The chord equations show that the component labels for the six colors are independent modulo constants.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm (V × Bool)}
  {U : V → V × Bool → ZMod 2}
  {K : Type} [Field K] [Algebra (ZMod 2) K]

def values (U : V → V × Bool → ZMod 2) (c : V → K) (p : V × Bool) : K :=
  ∑ u, algebraMap (ZMod 2) K (U u p) * c u

def lifted (K : Type) [Field K] [Algebra (ZMod 2) K] (U : V → V × Bool → ZMod 2)
    (v u : V) : K := algebraMap (ZMod 2) K (entry U v u)

def pack (t : K) (p : Binary.Tint) : K :=
  algebraMap (ZMod 2) K p.1 + t * algebraMap (ZMod 2) K p.2

theorem values_step (hu : Columns R U) (c : V → K) (p : V × Bool) :
    values U c (R p) - values U c p = c p.1 := by
  simp only [values, ← sum_sub_distrib, ← sub_mul, ← map_sub, hu _ p]
  simp

omit [DecidableEq V] in
theorem values_diff (U : V → V × Bool → ZMod 2) (c : V → K) (v : V) :
    values U c (v,false) - values U c (v,true) = ∑ u, lifted K U v u * c u := by
  simp only [values, ← sum_sub_distrib, ← sub_mul, ← map_sub, lifted, entry]

end RailBridge.Chords

/-!
# Chord gradients

If a weight map obeys `Resolves` on one cycle, each gradient pair `(f, z)` is constant.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm (V × Bool)}
  {U : V → V × Bool → ZMod 2}
  {K : Type} [Field K] [Algebra (ZMod 2) K]

omit [Fintype V] [DecidableEq V] in
private lemma single_const {α : Type*} (hr : Single R) {g : V × Bool → α}
    (hg : ∀ p, g (R p) = g p) (p q : V × Bool) : g p = g q := by
  classical
  have h := hr (fun a => decide (g a = g q)) (fun a => by simp [hg a]) p q
  simpa using h

theorem Resolves.gradients {c : V → K} (hr : Single R) (hu : Columns R U)
    (h : Resolves (lifted K U) univ c) {f z : V → K}
    (hz : ∀ p, z (R p).1 - z p.1 = values U c (R p) * (f (R p).1 - f p.1)) :
    ∀ u v, f u = f v ∧ z u = z v := by
  let y : V × Bool → K :=
    fun p => values U c p * f p.1 - z p.1 - values U (fun u => c u * f u) p
  have hy : ∀ p, y (R p) = y p := by
    intro p
    apply sub_eq_zero.mp
    have h1 := values_step hu c p
    have h2 := values_step hu (fun u => c u * f u) p
    have h3 := hz p
    dsimp only [y]
    linear_combination f p.1 * h1 - h2 - h3
  have hrow : ∀ v ∈ (univ : Finset V), row (lifted K U) univ c f v = 0 := by
    intro v _
    have hpair : y (v, true) - y (v, false) = 0 :=
      sub_eq_zero.mpr (single_const hr hy (v, true) (v, false))
    have hdiff : row (lifted K U) univ c f v = y (v, true) - y (v, false) := by
      rw [row]
      calc
        ∑ u ∈ univ, lifted K U v u * c u * (f u - f v)
            = (∑ u, lifted K U v u * (c u * f u)) - (∑ u, lifted K U v u * c u) * f v := by
              rw [sum_mul, ← sum_sub_distrib]
              refine sum_congr rfl fun u _ => ?_
              ring
        _ = (values U (fun u => c u * f u) (v, false) -
              values U (fun u => c u * f u) (v, true)) -
            (values U c (v, false) - values U c (v, true)) * f v := by
              rw [← values_diff U (fun u => c u * f u) v, ← values_diff U c v]
        _ = y (v, true) - y (v, false) := by
              dsimp only [y]
              ring
    rw [hdiff, hpair]
  have hf : ∀ u v, f u = f v := fun u v => h f hrow u (mem_univ u) v (mem_univ v)
  have hzinv : ∀ p, z (R p).1 = z p.1 := by
    intro p
    have hstep := hz p
    rw [hf (R p).1 p.1, sub_self, mul_zero] at hstep
    exact sub_eq_zero.mp hstep
  intro u v
  exact ⟨hf u v, single_const hr (g := fun p => z p.1) hzinv (u, false) (v, false)⟩

#print axioms Resolves.gradients

end RailBridge.Chords

/-!
# Edge equations for `pack`

The `pack` map gives the field equation for aligned pairs on each chord edge.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm (V × Bool)}
  {U : V → V × Bool → ZMod 2}
  {K : Type} [Field K] [Algebra (ZMod 2) K]

private lemma pack_sub (t : K) (a b : Binary.Tint) :
    pack t (a - b) = pack t a - pack t b := by
  simp only [pack, Prod.fst_sub, Prod.snd_sub, map_sub]
  ring

private lemma pack_scale {t : K} (ht : t * t = 1 + t) (a u : Binary.Tint) :
    pack t (Binary.scale a u) = pack t a * pack t u := by
  simp only [pack, Binary.scale, map_add, map_mul]
  linear_combination -(algebraMap (ZMod 2) K a.2 * algebraMap (ZMod 2) K u.2) * ht

omit [Fintype V] [DecidableEq V] in
theorem align_pack {t : K} (ht : t*t = 1+t) {w : V × Bool → K}
    {p : V × Bool → Binary.Tint} (hp : ∀ e, pack t (p e) = w (R e))
    {f h : V → Binary.Tint} (hh : Binary.Aligned (edge R) p f h) :
    ∀ e, pack t (h (R e).1) - pack t (h e.1) =
      w (R e) * (pack t (f (R e).1) - pack t (f e.1)) := by
  intro e
  have he := congrArg (pack t) (hh e)
  simp only [edge, pack_sub, pack_scale ht, hp e] at he
  rw [← neg_sub (pack t (h e.1)), ← neg_sub (pack t (f e.1)), he, mul_neg]

#print axioms align_pack

end RailBridge.Chords

/-!
# Conservation of chord values

At each visit the change in value depends only on the vertex.
If `pack t` is injective, the two bits of each edge color give two binary flows.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm (V × Bool)}
  {U : V → V × Bool → ZMod 2}
  {K : Type} [Field K] [Algebra (ZMod 2) K]

omit [DecidableEq V] in
/-- For each vertex label `f`, the two visits give a zero sum. -/
theorem values_flow [CharP K 2] {w : V × Bool → K} {c : V → K}
    (hw : ∀ e, w (R e) - w e = c e.1) (f : V → ZMod 2) :
    (∑ e, w (R e) * algebraMap (ZMod 2) K (Binary.diff (edge R) f e)) = 0 := by
  let g : V → K := fun v => algebraMap (ZMod 2) K (f v)
  calc
    (∑ e, w (R e) * algebraMap (ZMod 2) K (Binary.diff (edge R) f e))
        = ∑ e, (w (R e) * g e.1 - w (R e) * g (R e).1) := by
          refine sum_congr rfl fun e _ => ?_
          simp only [Binary.diff, edge, map_sub, mul_sub, g]
    _ = (∑ e, w (R e) * g e.1) - (∑ e, w (R e) * g (R e).1) :=
          sum_sub_distrib
    _ = (∑ e, w (R e) * g e.1) - (∑ e, w e * g e.1) := by
          rw [Equiv.sum_comp R fun e => w e * g e.1]
    _ = ∑ e, (w (R e) - w e) * g e.1 := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun e _ => (sub_mul _ _ _).symm
    _ = ∑ e, c e.1 * g e.1 :=
          sum_congr rfl fun e _ => by rw [hw e]
    _ = 0 := by
          rw [Fintype.sum_prod_type]
          exact sum_eq_zero fun v _ => by
            rw [Fintype.sum_bool, CharTwo.add_self_eq_zero]

private lemma pack_zero (t : K) : pack t (0, 0) = 0 := by
  simp [pack]

private lemma pack_sum_mul {ι : Type*} (t : K) (s : Finset ι)
    (q : ι → Binary.Tint) (d : ι → ZMod 2) :
    pack t (∑ i ∈ s, (q i).1 * d i, ∑ i ∈ s, (q i).2 * d i) =
      ∑ i ∈ s, pack t (q i) * algebraMap (ZMod 2) K (d i) := by
  simp only [pack, map_sum, map_mul, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul]

omit [DecidableEq V] in
/-- An injective `pack t` map separates the two coordinates into two binary flows. -/
theorem packed_flows [CharP K 2] {t : K} (ht : Function.Injective (pack t))
    {w : V × Bool → K} {c : V → K} (hw : ∀ e, w (R e) - w e = c e.1)
    {p : V × Bool → Binary.Tint}
    (hp : ∀ e, pack t (p e) = w (R e)) :
    Binary.Flow (edge R) (fun e => (p e).1) ∧ Binary.Flow (edge R) (fun e => (p e).2) := by
  have hpair : ∀ f : V → ZMod 2,
      (∑ e, (p e).1 * Binary.diff (edge R) f e, ∑ e, (p e).2 * Binary.diff (edge R) f e) =
        (0, 0) := by
    intro f
    apply ht
    rw [pack_sum_mul, pack_zero]
    simpa only [hp] using values_flow hw f
  exact ⟨fun f => congrArg Prod.fst (hpair f), fun f => congrArg Prod.snd (hpair f)⟩

#print axioms values_flow
#print axioms packed_flows

end RailBridge.Chords

/-!
# Basis of the four-element field

A field with four elements and `CharP K 2` has a quadratic generator and a basis from `ZMod 2`.
-/

namespace RailBridge.Chords
open Finset
variable {K : Type} [Field K]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem four_bit_basis [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (hk : Fintype.card K = 4) :
    ∃ t : K, t*t = 1+t ∧ Function.Bijective (fun p : ZMod 2 × ZMod 2 =>
      algebraMap (ZMod 2) K p.1 + t * algebraMap (ZMod 2) K p.2) := by
  classical
  have hlt : ({0, 1} : Finset K).card < (univ : Finset K).card := by
    rw [card_univ, hk]
    exact (card_insert_le _ _).trans_lt (by norm_num)
  obtain ⟨t, -, ht⟩ := exists_mem_not_mem_of_card_lt_card hlt
  have ht0 : t ≠ 0 := by intro h; exact ht (by simp [h])
  have ht1 : t ≠ 1 := by intro h; exact ht (by simp [h])
  refine ⟨t, ?_, ?_⟩
  · have h3 : t ^ 3 = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one t ht0
      rwa [hk] at h
    have hfac : (t - 1) * (t * t + (1 + t)) = 0 := by
      calc (t - 1) * (t * t + (1 + t)) = t ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr h3
    have hsum : t * t + (1 + t) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht1)
    have hadd : t * t + (1 + t) + (1 + t) = t * t := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [← hadd, hsum, zero_add]
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hk]⟩
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have heq : t * algebraMap (ZMod 2) K (b₁ - b₂) = algebraMap (ZMod 2) K (a₂ - a₁) := by
      rw [map_sub, map_sub]
      linear_combination h
    rcases zmod2_eq_zero_or_one (b₁ - b₂) with hb | hb
    · have hb' : b₁ = b₂ := sub_eq_zero.mp hb
      rw [hb, map_zero, mul_zero] at heq
      have ha : a₂ - a₁ = 0 := (map_eq_zero (algebraMap (ZMod 2) K)).mp heq.symm
      exact Prod.ext (sub_eq_zero.mp ha).symm hb'
    · rw [hb, map_one, mul_one] at heq
      rcases zmod2_eq_zero_or_one (a₂ - a₁) with ha | ha
      · rw [ha, map_zero] at heq; exact (ht0 heq).elim
      · rw [ha, map_one] at heq; exact (ht1 heq).elim

#print axioms four_bit_basis

variable {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm (V × Bool)}
    {U : V → V × Bool → ZMod 2}

omit [DecidableEq V] in
theorem colors_of_steps {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L] [Fintype L]
    (hk : Fintype.card L = 4) {w : V × Bool → L} {s : V → L}
    (hw : ∀ e, w (R e) - w e = s e.1)
    (heq : ∀ f h : V → L, (∀ e, h (R e).1 - h e.1 = w (R e) * (f (R e).1 - f e.1)) →
      ∀ u v, f u = f v ∧ h u = h v) :
    ∃ p, Binary.Rigid (edge R) p ∧ Binary.Flow (edge R) (fun e => (p e).1) ∧
      Binary.Flow (edge R) (fun e => (p e).2) := by
  obtain ⟨t, ht, hb⟩ := four_bit_basis hk
  change Function.Bijective (pack t) at hb
  choose p hp using fun e => hb.surjective (w (R e))
  refine ⟨p, ?_, packed_flows hb.injective hw hp⟩
  intro f z hz u v
  have he := heq (fun i => pack t (f i)) (fun i => pack t (z i)) (align_pack ht hp hz) u v
  exact ⟨hb.injective he.1, hb.injective he.2⟩

theorem Buildable.colors (hr : Single R) (hu : Columns R U)
    (h : Buildable (entry U) univ) :
    ∃ p, Binary.Rigid (edge R) p ∧ Binary.Flow (edge R) (fun e => (p e).1) ∧
      Binary.Flow (edge R) (fun e => (p e).2) := by
  classical
  let L := GaloisField 2 2
  letI : Fintype L := Fintype.ofFinite L
  have hk : Fintype.card L = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    decide
  have hA : Buildable (lifted L U) univ := h.map (algebraMap (ZMod 2) L)
  obtain ⟨c, hc, -⟩ := hA.resolves hk (fun i j => by simp only [lifted, entry_symm hu i j])
  exact colors_of_steps hk (values_step hu c) (fun _ _ he => hc.gradients hr hu he)

open TSPRealTours FractionalCuts

/-- The same three choices of complementary colors work for all partitions and all metrics. -/
theorem Buildable.tours [Nontrivial V] (hr : Single R) (hu : Columns R U)
    (h : Buildable (entry U) univ) (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        objective c (graphPoint 4 (edge R)) := by
  obtain ⟨p, hp, hx, hy⟩ := h.colors hr hu
  apply hp.pencil.independent.tours hp.connected _ (Binary.triple_flow hx hy) o
  intro f
  simp only [edge, sum_add_distrib]
  rw [Equiv.sum_comp R (fun e => f e.1), CharTwo.add_self_eq_zero]

#print axioms Buildable.tours

end RailBridge.Chords
