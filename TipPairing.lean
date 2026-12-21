import PortOrder
import EvenPairing
import CoreWalk

/-!
# Pairs of spokes from port orders

Each edge has a minimum of one endpoint in `K`.
Each vertex in the complement of `K` has an order on its four cut edges.
Put the first two edges at each such vertex in `R`.
Put the last two in `B`.
-/

namespace RailBridge.Uniform
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq E] in
lemma exists_outside_border {K : Finset V}
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K) {e : E} (he : e ∉ inside g K) :
    ∃ i : {v : V // v ∉ K}, e ∈ border g {i.val} := by
  rw [mem_inside, not_and_or] at he
  rcases hi e with h1 | h2
  · have h2 : (g e).2 ∉ K := he.resolve_left (not_not.mpr h1)
    refine ⟨⟨(g e).2, h2⟩, ?_⟩
    simp only [mem_border, mem_singleton]
    exact fun h => h2 (h.mpr trivial ▸ h1)
  · have h1 : (g e).1 ∉ K := he.resolve_right (not_not.mpr h2)
    refine ⟨⟨(g e).1, h1⟩, ?_⟩
    simp only [mem_border, mem_singleton]
    exact fun h => h1 (h.mp trivial ▸ h2)

omit [Fintype V] [DecidableEq E] in
private lemma map_tip_eq {f : V → V} {v : V} {e : E}
    (he : e ∈ border g {v}) (hf : f (g e).1 = f (g e).2) :
    f (tip g v e) = f v := by
  rcases (tip_edge he).2 with h | h
  · rw [h] at hf
    exact hf.symm
  · rw [h] at hf
    exact hf

variable {K : Finset V}
    (s : ∀ i : {v : V // v ∉ K}, Fin 4 ≃ ↥(border g {i.val}))

include s in
/-- Use the order `s` to divide the spokes into `R` and `B`. -/
theorem tip_pairing (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K) :
    ∃ R B : Finset E, Disjoint R (inside g K) ∧ Disjoint B (inside g K) ∧
      Disjoint R B ∧ R ∪ B ∪ inside g K = univ ∧
      (∀ v ∉ K, (R ∩ border g {v}).card = 2) ∧
      (∀ v ∉ K, (B ∩ border g {v}).card = 2) ∧
      ∀ a b : V → V, (∀ e ∈ R, a (g e).1 = a (g e).2) →
        (∀ e ∈ B, b (g e).1 = b (g e).2) →
        FourPorts.Follows (fun (i : {v : V // v ∉ K}) (j : Fin 4) => tip g i.val (s i j).val) a b := by
  let pick (S : Finset (Fin 4)) : Finset E :=
    univ.biUnion fun i : {v : V // v ∉ K} => S.image fun j => (s i j).val
  have hmem (S : Finset (Fin 4)) (i : {v : V // v ∉ K}) {j : Fin 4} (hj : j ∈ S) :
      (s i j).val ∈ pick S :=
    mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _ hj⟩
  have hdis_in (S : Finset (Fin 4)) : Disjoint (pick S) (inside g K) := by
    refine (disjoint_biUnion_left _ _ _).mpr fun i _ => ?_
    refine disjoint_left.mpr fun e he => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.mp he
    exact disjoint_left.mp (disjoint_border_core (g := g) (fun _ => mem_inside) i.prop) (s i j).prop
  have hinter (S : Finset (Fin 4)) (i : {v : V // v ∉ K}) :
      pick S ∩ border g {i.val} = S.image fun j => (s i j).val := by
    ext e
    simp only [pick, mem_inter, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨⟨i', j, hj, rfl⟩, hei⟩
      have heq : i' = i :=
        Subtype.ext (eq_of_mem_border_outside hi i'.prop i.prop (s i' j).prop hei)
      subst heq
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨i, j, hj, rfl⟩, (s i j).prop⟩
  have hcard (S : Finset (Fin 4)) (v : V) (hv : v ∉ K) :
      (pick S ∩ border g {v}).card = S.card := by
    rw [hinter S ⟨v, hv⟩]
    exact card_image_of_injective S (Subtype.val_injective.comp (s ⟨v, hv⟩).injective)
  refine ⟨pick {0, 1}, pick {2, 3}, hdis_in _, hdis_in _, ?_, ?_,
    fun v hv => (hcard {0, 1} v hv).trans (by decide),
    fun v hv => (hcard {2, 3} v hv).trans (by decide), ?_⟩
  · rw [disjoint_left]
    intro e h01 h23
    simp only [pick, mem_biUnion, mem_univ, true_and, mem_image] at h01 h23
    obtain ⟨i₁, j₁, hj₁, rfl⟩ := h01
    obtain ⟨i₂, j₂, hj₂, heq⟩ := h23
    have hi12 : i₂ = i₁ :=
      Subtype.ext (eq_of_mem_border_outside hi i₂.prop i₁.prop (s i₂ j₂).prop (heq ▸ (s i₁ j₁).prop))
    subst hi12
    have hj : j₂ = j₁ := (s i₂).injective (Subtype.ext heq)
    subst hj
    fin_cases j₂ <;> simp at hj₁ hj₂
  · rw [eq_univ_iff_forall]
    intro e
    by_cases hei : e ∈ inside g K
    · exact mem_union_right _ hei
    · obtain ⟨i, he⟩ := exists_outside_border hi hei
      obtain ⟨j, hsj⟩ : ∃ j, (s i j).val = e :=
        ⟨(s i).symm ⟨e, he⟩, congrArg Subtype.val ((s i).apply_symm_apply ⟨e, he⟩)⟩
      rw [← hsj]
      refine mem_union_left _ ?_
      fin_cases j
      · exact mem_union_left _ (hmem {0, 1} i (by decide))
      · exact mem_union_left _ (hmem {0, 1} i (by decide))
      · exact mem_union_right _ (hmem {2, 3} i (by decide))
      · exact mem_union_right _ (hmem {2, 3} i (by decide))
  · intro a b ha hb i
    refine ⟨?_, ?_⟩
    · exact (map_tip_eq (s i 0).prop (ha _ (hmem {0, 1} i (by decide)))).trans
        (map_tip_eq (s i 1).prop (ha _ (hmem {0, 1} i (by decide)))).symm
    · exact (map_tip_eq (s i 2).prop (hb _ (hmem {2, 3} i (by decide)))).trans
        (map_tip_eq (s i 3).prop (hb _ (hmem {2, 3} i (by decide)))).symm

#print axioms tip_pairing

end RailBridge.Uniform
