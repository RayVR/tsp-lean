import CubicShores.Walks

/-!
# Rotate the three reserves of each color

A color class on 2k vertices has k edges. Index the edges by residues
modulo k. Use each translate of a set of three residues once.
-/

namespace CubicShores
open Finset RailBridge
open Hexagon (Wiring Walk)

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {w : Wiring V E} {c : E → Fin 3}

omit [DecidableEq V] [Nonempty V] [DecidableEq E] in
theorem size_color (hm : ∀ i v, ∃! j, c (w.edge v j) = i) (i : Fin 3) :
    Fintype.card V = 2 * Fintype.card {e // c e = i} := by
  have hv (v : V) : (∑ j, if c (w.edge v j) = i then 1 else 0 : ℕ) = 1 := by
    obtain ⟨k,hk,hu⟩ := hm i v
    have hh (j) : c (w.edge v j) = i ↔ j = k :=
      ⟨hu j,by rintro rfl; exact hk⟩
    simp [hh]
  have h := w.slot_sum (fun v j => if c (w.edge v j) = i then 1 else (0 : ℕ))
  simp only [hv,sum_const,card_univ,smul_eq_mul,mul_one,w.port_edge,Fintype.card_bool,
    ← mul_sum] at h
  rw [Fintype.card_subtype,card_filter]
  exact h

omit [DecidableEq V] [Nonempty V] in
theorem reserve {k : ℕ} (h : Fintype.card V = 2 * k) (hk : 3 ≤ k)
    (hm : ∀ i v, ∃! j, c (w.edge v j) = i) :
    ∃ D : Fin k → Fin 3 → Finset E, (∀ t i, (D t i).card ≤ 3) ∧
      ∀ e, (univ.filter fun t => e ∈ D t (c e)).card = 3 := by
  letI : NeZero k := ⟨by omega⟩
  let φ (i : Fin 3) : Fin k ≃ {e // c e = i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    have := size_color hm i
    omega)
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := 3)
    (by simpa using hk)
  let D (t : Fin k) (i : Fin 3) := S.image fun s => (φ i (t+s)).val
  refine ⟨D,fun t i => card_image_le.trans hs.le,?_⟩
  intro e
  let a : Fin k := (φ (c e)).symm ⟨e,rfl⟩
  have he : (univ.filter fun t => e ∈ D t (c e)) = S.image (fun s => a-s) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,D,mem_image]
    constructor
    · rintro ⟨s,hs',he⟩
      have ha : t + s = a := (φ (c e)).injective (by
        unfold a
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext he)
      exact ⟨s,hs',(eq_sub_iff_add_eq.mpr ha).symm⟩
    rintro ⟨s,hs',rfl⟩
    exact ⟨s,hs',by simp [a]⟩
  rw [he,card_image_of_injective _ (fun _ _ h => sub_right_injective h)]
  exact hs

theorem strict_walks {z : V → Bool} (hz : Bipartite w z) (hn : Noncrossing w)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    {k : ℕ} (h : Fintype.card V = 2 * k) (hk : 3 ≤ k) :
    ∃ m : Fin k × Fin 3 × Fin 3 → E → ℕ,
      (∀ j, Walk w (m j)) ∧ ∀ e, (∑ j, m j e) ≤ 8*k-6 := by
  obtain ⟨c,hm,hw⟩ := nine_walks hz hn hc
  obtain ⟨D,hd,hs⟩ := reserve h hk hm
  choose m ht _ hb using fun t => hw (D t) (hd t)
  refine ⟨fun j => m j.1 j.2.1 j.2.2,fun j => ht _ _ _,?_⟩
  intro e
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine (sum_le_sum (fun t _ => hb t e)).trans ?_
  have h₁ := hs e
  rw [card_filter] at h₁
  have h₂ : (∑ t, if e ∈ D t (c e) then 6 else 8 : ℕ) +
      2 * (∑ t, if e ∈ D t (c e) then 1 else 0) = ∑ _ : Fin k, 8 := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split <;> decide
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₂
  omega

end CubicShores
