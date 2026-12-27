import TripleLines.Six

/-!
# Four edges to spare

On each nontrivial partition the sum of the six deficits
costs four edges less than the available bound. The cut
hypothesis on the triples gives all required cut bounds.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {k : E → Fin 4}
    {l : V → I} {T R J : Finset I} {H : Finset E}

variable {P : Finset E}

private theorem hit (hw : WideTriples g k) {U : Finset V}
    (h₁ : U.Nonempty) (h₂ : Uᶜ.Nonempty) :
    ∃ d, 0 < (edges k d ∩ border g U).card ∧
      (edges k d ∩ border g U).card + 3 ≤ (border g U).card := by
  have h := (hw 0).1 U h₁ h₂
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) h)
  refine ⟨k e,card_pos.mpr ⟨e,mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,(mem_inter.mp he).2⟩⟩,?_⟩
  exact (Nat.add_le_add_left ((hw (k e)).1 U h₁ h₂) _).trans_eq (other_three k _ _)

theorem WideTriples.quartic (hw : WideTriples g k) (hp : Proper g k) : Quartic g := by
  constructor
  · intro v
    obtain ⟨a,ha,hs,_⟩ := hp v
    rw [← hs,card_image_of_injective _ ha,card_univ,Fintype.card_fin]
  intro f hf
  obtain ⟨u,v,h⟩ := hf
  let U := univ.filter fun t => f t = true
  have hn : U.Nonempty ∧ Uᶜ.Nonempty := by
    cases hu : f u <;> cases hv : f v <;> simp [hu,hv] at h
    · exact ⟨⟨v,by simp [U,hv]⟩,⟨u,by simp [U,hu]⟩⟩
    · exact ⟨⟨u,by simp [U,hu]⟩,⟨v,by simp [U,hv]⟩⟩
  obtain ⟨d,hd,hd'⟩ := hit hw hn.1 hn.2
  rw [card_border_boundary,show (fun v => decide (v ∈ U)) = f by funext v; simp [U]] at hd'
  omega

private theorem part_budget (hp : Proper g k) (hw : WideTriples g k) {U : Finset V}
    (h₁ : U.Nonempty) (h₂ : Uᶜ.Nonempty) :
    4 + (if Even U.card then 4 else 0) ≤ (border g U).card +
      2 * (if Even U.card ∧ (border g U).card = 6 then 1 else 0) := by
  obtain ⟨d,hd,hd'⟩ := hit hw h₁ h₂
  by_cases he : Even U.card
  · obtain ⟨p,hp'⟩ := hp.color_parity he d
    have hb : Even (border g U).card := by
      rw [card_border_boundary]
      exact cut_even (hw.quartic hp) U
    obtain ⟨q,hq⟩ := hb
    simp only [he,if_true,true_and]
    split <;> omega
  simp [he]
  omega

theorem block_sum (h : Flat g Pᶜ l) : ∑ i, (border g (block l i)).card ≤ 2 * P.card := by
  have step (e : E) :
      (∑ i, jump (decide ((g e).1 ∈ block l i)) (decide ((g e).2 ∈ block l i))) ≤
        if e ∈ P then 2 else 0 := by
    by_cases he : e ∈ P
    · simpa [he] using two_ends (some (l (g e).1)) (some (l (g e).2))
    simp [he,h e (mem_compl.mpr he),jump]
  simp only [card_border_boundary,boundary]
  rw [sum_comm]
  refine (sum_le_sum (fun e _ => step e)).trans_eq ?_
  rw [← sum_filter]
  simp [mul_comm]

variable {Y : Type} [DecidableEq Y] {f : Fin 3 × Bool → V → Y}

private theorem few_exits (hp : Proper g k) {U : Finset V}
    (he : Even U.card) (hc : (border g U).card ≤ 8)
    (ht : ∀ d, (edges k d ∩ border g U).card ≠ 2) :
    ((border g U).image k).card ≤ 2 := by
  let S := (border g U).image k
  have h (d) (hd : d ∈ S) : 4 ≤ (edges k d ∩ border g U).card := by
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd
    have hh := card_pos.mpr (show (edges k (k e) ∩ border g U).Nonempty from
      ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,he'⟩⟩)
    obtain ⟨m,hm⟩ := hp.color_parity he (k e)
    have := ht (k e)
    omega
  have hs := (sum_le_sum h).trans (sum_le_sum_of_subset (subset_univ S))
  rw [sum_const,smul_eq_mul,color_sum] at hs
  change S.card ≤ 2
  omega

/-- In an equality case each part of width above four has at most two exit colors. -/
theorem four_spare (hp : Proper g k) (hw : WideTriples g k) (u : V)
    (hl : Function.Surjective l) (h : Flat g Pᶜ l)
    (hf : ∀ i, Respects g l (color (cut k i.1) i.2) (f i)) :
    (∑ i, deficit (f i)) = 0 ∨
      2 * (∑ i, deficit (f i)) + 4 ≤ P.card ∧
        (2 * (∑ i, deficit (f i)) + 4 = P.card → ∀ i, (border g (block l i)).card ≠ 4 →
          ((border g (block l i)).image k).card ≤ 2) := by
  by_cases hn : 2 ≤ Fintype.card I
  · right
    obtain ⟨hd,ht⟩ := six_gain hp hw hn hl u hf
    have hh (i : I) : 4 + (if Even (block l i).card then 4 else 0) ≤
        (border g (block l i)).card +
          2 * (if Even (block l i).card ∧ (border g (block l i)).card = 6 then 1 else 0) := by
      obtain ⟨v,hv⟩ := hl i
      obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card I) i
      obtain ⟨w,hw'⟩ := hl j
      exact part_budget hp hw (U := block l i) ⟨v,mem_block.mpr hv⟩ ⟨w,by simp [hw',hj]⟩
    have hc := sum_le_sum (s := univ) (fun i _ => hh i)
    have he := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hh i)).mp
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,card_univ,smul_eq_mul] at hc
    rw [← sum_filter,sum_const,smul_eq_mul] at hc
    have := block_sum h
    have hs : 4 * Fintype.card I + 4 * evenCount l ≤
        (∑ i, (border g (block l i)).card) + 2 * (sixParts g l).card := by
      simpa only [sixParts,evenCount,block,mul_comm] using hc
    refine ⟨by omega,fun heq i hi => ?_⟩
    have hx := ht (by omega)
    have hh' := he (by
      simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,card_univ,smul_eq_mul]
      rw [← sum_filter,sum_const,smul_eq_mul]
      have hsum : 4 * Fintype.card I + 4 * evenCount l =
          (∑ i, (border g (block l i)).card) + 2 * (sixParts g l).card := by omega
      simpa only [sixParts,evenCount,block,mul_comm] using hsum) i (mem_univ _)
    by_cases hv : Even (block l i).card
    · exact few_exits hp hv (by simp only [hv,if_true,true_and] at hh'; split at hh' <;> omega)
        (hx _ hv)
    simp [hv] at hh'
    omega
  left
  haveI : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  refine sum_eq_zero fun i _ => ?_
  have he : univ.image (f i) = {f i u} := by
    ext y
    simp only [mem_image,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨v,rfl⟩
      exact (hf i).2 v u (Subsingleton.elim _ _)
    exact fun h => ⟨u,h.symm⟩
  simp [deficit,he]

#print axioms WideTriples.quartic
#print axioms four_spare

/-- Four edges can be left out of the repair budget on each nonzero test. -/
def Spare (g : E → V × V) (p : Fin 3 → E → Bool) : Prop :=
  ∀ {Y : Type} [DecidableEq Y] (P : Finset E) (f : Fin 3 × Bool → V → Y),
    (∀ i e, e ∈ color (p i.1) i.2 ∨ e ∉ P → f i (g e).1 = f i (g e).2) →
    (∑ i, deficit (f i)) = 0 ∨ 2 * (∑ i, deficit (f i)) + 4 ≤ P.card

/-- Each division of the four colors into two pairs gives a complementary pair of rows. -/
def Reserve (g : E → V × V) (k : E → Fin 4) : Prop := Spare g (cut k)

theorem WideTriples.reserve (hw : WideTriples g k) (hp : Proper g k) (u : V) :
    Reserve g k := by
  intro Y _ P f hf
  exact (four_spare hp hw u (HalfCuts.label_surjective _) (free_labels g P)
    (fun i => respects_free (hf i))).imp_right And.left

#print axioms WideTriples.reserve

end
end RailBridge.PairRank
