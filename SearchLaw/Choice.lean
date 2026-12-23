import SearchLaw.Tours
import PriceSplice
import PartRoot

/-!
# A choice of a second edge at the root

If the first edge occurs in all rows, parity requires one or three more edges.
The three other edge counts add to the number of rows.
Thus each row has one second edge. Keep a cheapest row for each choice.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq E] {B : Finset E} {t : E}
    {q : ℕ} {X : Fin (3*q) → Finset E}

private theorem second_count (hB : B.card = 4) (ht : t ∈ B)
    (hx : ∀ i, t ∈ X i) (he : ∀ i, Even (X i ∩ B).card)
    (hc : ∀ e ∈ B.erase t, (∑ i, if e ∈ X i then 1 else 0) = q) (i : Fin (3*q)) :
    (B.erase t ∩ X i).card = 1 := by
  have lower (j) (_ : j ∈ univ) : 1 ≤ (B.erase t ∩ X j).card := by
    have hp := card_erase_add_one (mem_inter.mpr ⟨hx j,ht⟩)
    obtain ⟨k,hk⟩ := he j
    rw [inter_comm,inter_erase]
    omega
  have hs : (∑ _ : Fin (3*q), 1) = ∑ j, (B.erase t ∩ X j).card := by
    have hw (j) : (B.erase t ∩ X j).card = ∑ e ∈ B.erase t, if e ∈ X j then 1 else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,card_eq_sum_ones]
    simp_rw [hw]
    rw [sum_comm (s := univ) (t := B.erase t),sum_congr rfl hc,
      sum_const,sum_const,card_univ,Fintype.card_fin,card_erase_of_mem ht,hB]
    simp
  exact ((sum_eq_sum_iff_of_le lower).mp hs i (mem_univ _)).symm

/-- Take one row with each possible second edge. Their mean cost cannot increase. -/
theorem select_second (hB : B.card = 4) (ht : t ∈ B)
    (hx : ∀ i, t ∈ X i) (he : ∀ i, Even (X i ∩ B).card)
    (hc : ∀ e ∈ B.erase t, (∑ i, if e ∈ X i then 1 else 0) = q)
    (hq : 0 < q) (w : Fin (3*q) → ℝ) :
    ∃ z : E → Fin (3*q), (∀ e ∈ B.erase t, X (z e) ∩ B = {t,e}) ∧
      (q : ℝ) * ∑ e ∈ B.erase t, w (z e) ≤ ∑ i, w i := by
  let A (e) := univ.filter fun i => e ∈ X i
  have hcard (e) (h : e ∈ B.erase t) : (A e).card = q := by
    simpa only [A,card_filter] using hc e h
  haveI : Nonempty (Fin (3*q)) := ⟨⟨0,by omega⟩⟩
  choose! z hz hmin using fun e h => exists_min_image (A e) w
    (card_pos.mp (show 0 < (A e).card by rwa [hcard e h]))
  refine ⟨z,?_,?_⟩
  · intro e h
    have hi : e ∈ X (z e) := (mem_filter.mp (hz e h)).2
    have hp : (B.erase t ∩ X (z e)) = {e} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨h,hi⟩))
      rw [second_count hB ht hx he hc,card_singleton]
    rw [inter_comm,inter_erase] at hp
    rw [← insert_erase (mem_inter.mpr ⟨hx (z e),ht⟩),hp]
  have hrow (i) : (∑ e ∈ B.erase t, if e ∈ X i then w i else 0) = w i := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,second_count hB ht hx he hc,one_smul]
  rw [mul_sum]
  calc
    _ ≤ ∑ e ∈ B.erase t, ∑ i ∈ A e, w i := by
      refine sum_le_sum fun e h => ?_
      have hl := sum_le_sum (fun i hi => hmin e h i hi)
      rwa [sum_const,hcard e h,nsmul_eq_mul] at hl
    _ = ∑ i, w i := by
      simp only [A,sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => hrow i

#print axioms select_second

variable [DecidableEq V] [Fintype E]

theorem away_pair {g : E → Option V × Option V} {R F : Finset E} {e : E}
    (he : EvenState g R) (hc : Connected g (R ∪ F)) (hd : Disjoint F (star g none))
    (hs : R ∩ star g none = {t,e}) : Away g none (R ∪ F) := by
  intro f hf i j hi hj
  have ht : t ∈ star g none := (mem_inter.mp
    (show t ∈ R ∩ star g none by rw [hs]; simp)).2
  have hem : e ∈ R := (mem_inter.mp
    (show e ∈ R ∩ star g none by rw [hs]; simp)).1
  obtain ⟨u,hu⟩ : ∃ u : V, g t = (none,some u) ∨ g t = (some u,none) := by
    rcases h : g t with ⟨_|a,_|b⟩ <;> simp [star,h] at ht ⊢
  let z := Option.elim' (f (some u)) (fun v => f (some v))
  have hh (d) (h : d ∈ R ∪ F) (hd : d ∉ star g none) : z (g d).1 = z (g d).2 := by
    have hp := hf d h
    rcases he : g d with ⟨_|a,_|b⟩ <;> simp [star,he,z] at hp hd ⊢
    exact hp
  have hR := PairRank.last_edge he z e hem (by
    intro d hr hne
    by_cases h : d ∈ star g none
    · have ht' : d ∈ R ∩ star g none := mem_inter.mpr ⟨hr,h⟩
      rw [hs,mem_insert,mem_singleton] at ht'
      rw [ht'.resolve_right hne]
      rcases hu with hu|hu <;> rw [hu] <;> rfl
    exact hh d (mem_union_left _ hr) h)
  have hall : ∀ d ∈ R ∪ F, z (g d).1 = z (g d).2 := by
    intro d h
    rcases mem_union.mp h with h'|h'
    · exact hR d h'
    exact hh _ h (disjoint_left.mp hd h')
  have hij := hc z hall i j
  cases i <;> cases j <;> simp_all only [ne_eq,not_true_eq_false,Option.elim',z]

variable [Fintype V]

/-- Three connected choices for a given price. The same edge t belongs to all three.
Each other edge at the first vertex occurs in one choice. -/
theorem three_choices {g : E → V × V} {r : V}
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (ht : t ∈ star g r)
    (w : E → ℝ) {a d : ℝ} (hd : 0 ≤ d) (ho : ∀ e ∈ star g r, w e = 0)
    (hw : ∀ e ∉ star g r, a ≤ w e ∧ w e ≤ a+d) :
    ∃ R F : E → Finset E,
      (∀ j ∈ (star g r).erase t, EvenState g (R j) ∧ Connected g (R j ∪ F j) ∧
        Disjoint (F j) (star g r) ∧ R j ∩ star g r = {t,j}) ∧
      (∑ j ∈ (star g r).erase t, ((∑ e ∈ R j, w e) + 2 * ∑ e ∈ F j, w e)) ≤
          2 * (∑ e, w e) + (Fintype.card V - (2:ℝ)) * d := by
  obtain ⟨L,h,hr,hx⟩ := search_with_link hg hl h6 hn ht
  have hroot : ∃ b ∈ L, b.center = r ∧ b.edges = star g r := ⟨_,hr,rfl,rfl⟩
  obtain ⟨D,hD⟩ := h.low
  obtain ⟨h₁,h₂⟩ := h.count hg hl hroot hD
  obtain ⟨hdis,hcard⟩ := h.first_star hg hroot hD
  obtain ⟨q,hq,X,he,hfix,hc,hf⟩ := h.fixed_rows hg hl h6 hn hr hx hD
  have hit (e) (hi : e ∈ (star g r).erase t) : (∑ i, if e ∈ X i then 1 else 0) = q := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hi
    rw [hf e hne,if_pos (mem_union_right _ hmem),mul_one]
  let cost (i) := (∑ e ∈ X i, w e) + 2 * ∑ e ∈ singles L \ X i, w e
  obtain ⟨z,hz,hprice⟩ := select_second (hg.degree r) ht hfix
    (fun i => CycleMidpoint.degree_even (he i) r) hit hq cost
  refine ⟨fun j => X (z j),fun j => singles L \ X (z j),
    fun j hj => ⟨he _,hc _,hdis.mono_left sdiff_subset,hz j hj⟩,?_⟩
  have hsum : (∑ i, cost i) =
      (q : ℝ) * (2 * (∑ e, w e) + 2 * (∑ e ∈ singles L, w e) - ∑ e ∈ D, w e) := by
    apply search_price hD.disjoint w
    intro e he'
    have hn : e ∉ star g r := fun h => he' (ho e h)
    rw [hf e (fun eq => hn (eq.symm ▸ ht))]
    simp [hn]
  have hlim := search_range h₁ (h₁.symm ▸ h₂) hdis hcard w hd
    (fun e h => (ho e h).ge) hw
  refine le_of_mul_le_mul_left ?_ (show 0 < (q : ℝ) by positivity)
  exact (hprice.trans_eq hsum).trans (mul_le_mul_of_nonneg_left (by linarith only [hlim])
    (Nat.cast_nonneg q))

#print axioms three_choices

end
end RailBridge.Paired
