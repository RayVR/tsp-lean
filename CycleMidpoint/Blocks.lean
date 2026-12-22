import BinaryAvoidance
import FourComplements
import FlowBoundary

/-!
# The cycles in an even edge partition

A minimal nonempty even set of edges has degree two at each vertex that it meets.
The binary cycle count proves this without an orientation of the edges.
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B : Finset E} {U : Finset V} {v : V}

def vertices (g : E → V × V) (A : Finset E) : Finset V :=
  A.image (fun e => (g e).1) ∪ A.image (fun e => (g e).2)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem ends_mem {e : E} (he : e ∈ A) :
    (g e).1 ∈ vertices g A ∧ (g e).2 ∈ vertices g A :=
  ⟨mem_union_left _ (mem_image_of_mem _ he), mem_union_right _ (mem_image_of_mem _ he)⟩

omit [Fintype V] [DecidableEq E] in
theorem star_iff (hl : ∀ e, (g e).1 ≠ (g e).2) {e : E} :
    e ∈ star g v ↔ (g e).1 = v ∨ (g e).2 = v := by
  by_cases h : (g e).1 = v
  · simp [Paired.star, h, (hl e).symm.trans_eq h]
  · simp [Paired.star, h]

omit [Fintype V] in
theorem vertex_iff (hl : ∀ e, (g e).1 ≠ (g e).2) :
    v ∈ vertices g A ↔ (A ∩ star g v).Nonempty := by
  simp only [vertices, mem_union, mem_image, Finset.Nonempty, mem_inter, star_iff hl]
  constructor
  · rintro (⟨e, he, h⟩|⟨e, he, h⟩)
    · exact ⟨e, he, .inl h⟩
    · exact ⟨e, he, .inr h⟩
  · rintro ⟨e, he, (h|h)⟩
    · exact .inl ⟨e, he, h⟩
    · exact .inr ⟨e, he, h⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem vertices_mono (hab : A ⊆ B) : vertices g A ⊆ vertices g B :=
  union_subset_union (image_mono _ hab) (image_mono _ hab)

omit [Fintype V] [Fintype E] in
theorem vertices_union (g : E → V × V) (A B : Finset E) :
    vertices g (A ∪ B) = vertices g A ∪ vertices g B := by
  simp only [vertices, image_union]
  ac_rfl

omit [Fintype V] in
theorem degree_even (ha : EvenState g A) (v : V) : Even (A ∩ star g v).card := by
  have h : star g v = border g {v} := by
    ext e
    simp [Paired.star]
  rw [h]
  exact even_inter_border ha _

private theorem count_parts (hU : U.Nonempty) (hs : vertices g A ⊆ U) :
    Fintype.card V + 1 ≤ U.card + (clusters g A univ).parts.card := by
  obtain ⟨v, hv⟩ := hU
  let P := clusters g A univ
  have hsub : (insert v Uᶜ).card ≤ P.parts.card := by
    refine card_le_card_of_injOn P.part (fun a _ => P.part_mem.mpr (mem_univ a)) ?_
    intro a ha b hb hab
    have hp : b ∈ P.part a := by rw [hab]; exact mem_part.mpr ⟨mem_univ _, mem_univ _, (paths g A univ).refl b⟩
    have h := (mem_part.mp hp).2.2
    have heq (w : V) (hw : w ∉ U) : decide (a = w) = decide (b = w) := by
      refine h (fun x => decide (x = w)) (fun e he => ?_)
      have hmem := ends_mem (g := g) (mem_inter.mp he).1
      have h₁ : (g e).1 ≠ w := fun h' => hw (h' ▸ hs hmem.1)
      have h₂ : (g e).2 ≠ w := fun h' => hw (h' ▸ hs hmem.2)
      simp [h₁, h₂]
    rcases mem_insert.mp ha with ha | ha
    · rcases mem_insert.mp hb with hb | hb
      · exact ha.trans hb.symm
      · simpa using heq b (mem_compl.mp hb)
    · exact (by simpa using heq a (mem_compl.mp ha) : b = a).symm
  rw [card_insert_of_not_mem (by simpa using hv)] at hsub
  have htotal := card_compl_add_card U
  change Uᶜ.card + 1 ≤ (clusters g A univ).parts.card at hsub
  omega

theorem exists_even_subset (ha : A.Nonempty) (h : (vertices g A).card ≤ A.card) :
    ∃ B ⊆ A, B.Nonempty ∧ EvenState g B := by
  classical
  let P := (allCycles g).filter fun x => Disjoint (selected x) Aᶜ
  have hc := binary_count g Aᶜ
  rw [← filter_disjoint_card, sdiff_compl, inf_eq_inter, univ_inter] at hc
  have h₁ : 1 < P.card := by
    obtain ⟨a, ha⟩ := ha
    have hk := count_parts (g := g) (A := A) ⟨_, (ends_mem ha).1⟩ (Subset.refl _)
    have hp : 2 ^ Fintype.card V < 2 ^ (A.card + (clusters g A univ).parts.card) :=
      pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (by omega)
    rw [← hc] at hp
    exact lt_of_mul_lt_mul_right (by simpa using hp : 1 * 2 ^ Fintype.card V < P.card * 2 ^ Fintype.card V)
      (Nat.zero_le _)
  obtain ⟨x, hx, hne⟩ := exists_ne_of_one_lt_card h₁ 0
  obtain ⟨hflow, hdis⟩ := mem_filter.mp hx
  refine ⟨selected x, ?_, ?_, ?_⟩
  · exact fun e he => by_contra fun h => disjoint_left.mp hdis he (mem_compl.mpr h)
  · by_contra hn
    apply hne
    ext e
    by_contra hzero
    exact hn ⟨e, mem_filter.mpr ⟨mem_univ _, hzero⟩⟩
  · intro f
    rw [selected, sum_filter]
    have hsum : ∑ e : E, (if x e ≠ 0 then f (g e).1 + f (g e).2 else 0) =
        ∑ e : E, x e * Binary.diff g f e := by
      refine sum_congr rfl fun e _ => ?_
      generalize x e = a
      fin_cases a <;> simp [Binary.diff, CharTwo.sub_eq_add]
    rw [hsum]
    exact (mem_filter.mp hflow).2 f


omit [Fintype V] in
theorem sum_degrees (hl : ∀ e, (g e).1 ≠ (g e).2) (A : Finset E) :
    ∑ v ∈ vertices g A, (A ∩ star g v).card = 2 * A.card := by
  have h (v : V) : (A ∩ star g v).card = ∑ e ∈ A, if e ∈ star g v then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
  simp_rw [h]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he => ?_
  rw [sum_boole, Nat.cast_id]
  have hv : (vertices g A).filter (fun v => e ∈ star g v) = {(g e).1, (g e).2} := by
    ext v
    have hmem := ends_mem (g := g) he
    simp only [mem_filter, star_iff hl, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, h|h⟩
      · exact .inl h.symm
      · exact .inr h.symm
    · rintro (rfl|rfl)
      · exact ⟨hmem.1, .inl rfl⟩
      · exact ⟨hmem.2, .inr rfl⟩
  rw [hv, card_pair (hl e)]

/-- A minimal nonempty even edge set. -/
structure Circuit (g : E → V × V) (A : Finset E) : Prop where
  ne : A.Nonempty
  even : EvenState g A
  minimal : ∀ B ⊆ A, B.Nonempty → EvenState g B → B = A

theorem Circuit.card_le (h : Circuit g A) : A.card ≤ (vertices g A).card := by
  by_contra! ha
  obtain ⟨e, he⟩ := h.ne
  have hn : 0 < (vertices g A).card := card_pos.mpr ⟨_, (ends_mem he).1⟩
  have hc := card_erase_of_mem he
  have hm := card_le_card (vertices_mono (g := g) (erase_subset e A))
  obtain ⟨B, hb, hne, heven⟩ :=
    exists_even_subset (g := g) (A := A.erase e) (card_pos.mp (by omega)) (by omega)
  have hBA := h.minimal B (hb.trans (erase_subset e A)) hne heven
  exact not_mem_erase e A (hb (by rwa [hBA]))

theorem Circuit.degree (h : Circuit g A) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v : V} (hv : v ∈ vertices g A) : (A ∩ star g v).card = 2 := by
  have h₂ (w : V) (hw : w ∈ vertices g A) : 2 ≤ (A ∩ star g w).card := by
    have hp := card_pos.mpr ((vertex_iff hl).mp hw)
    have he := Nat.even_iff.mp (degree_even h.even w)
    omega
  by_contra hne
  have hlt : (∑ _ ∈ vertices g A, 2 : ℕ) <
      ∑ w ∈ vertices g A, (A ∩ star g w).card :=
    sum_lt_sum h₂ ⟨v, hv, lt_of_le_of_ne (h₂ v hv) (Ne.symm hne)⟩
  rw [sum_degrees hl, sum_const, smul_eq_mul] at hlt
  have := h.card_le
  omega

theorem Circuit.card (h : Circuit g A) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    A.card = (vertices g A).card := by
  have hc := sum_degrees hl A
  rw [sum_congr rfl (fun v hv => h.degree hl hv), sum_const, smul_eq_mul] at hc
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem rest_even (ha : EvenState g A) (hb : EvenState g B) (h : B ⊆ A) :
    EvenState g (A \ B) := by
  intro f
  have hd := sum_sdiff h (f := fun e => f (g e).1 + f (g e).2)
  rwa [ha f, hb f, add_zero] at hd

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem union_even (ha : EvenState g A) (hb : EvenState g B) (h : Disjoint A B) :
    EvenState g (A ∪ B) := by
  intro f
  rw [sum_union h, ha f, hb f, add_zero]

end CycleMidpoint
