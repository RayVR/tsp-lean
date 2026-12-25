import RecolorSigns
import CriticalRoot

/-!
# Individual credits and the choice of a repair edge

For an edge outside a cheapest repair, three tests at a price
level agree. Does the edge belong to a monochrome cut above the
level? Can it replace a repair above the level? Is the credit
for the edge alone above the level?
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E I : Type} [Fintype E] [DecidableEq E] {G : E → W × W}
    {P X : Finset E} {d : E} {w : E → ℝ} {t : ℝ}

/-- If a connection uses only free edges or edges of price at most
t, the same bound applies to the saving from the new edge. -/
private theorem connection_saving (hall : Connected G univ) (hw : ∀ a, 0 ≤ w a)
    (ht : 0 ≤ t) (hp : ∀ e, e ∈ P ↔ t < w e) (hs : Spans G (X ∪ Pᶜ) {d}) :
    fee G w X ≤ t + fee G w (X ∪ {d}) := by
  obtain ⟨A,hA,ha⟩ := fee_attained (X := X ∪ {d}) (w := w) hall
  rw [ha]
  by_cases h : Connected G (X ∪ A)
  · exact (fee_le hall h).trans (le_add_of_nonneg_left ht)
  have hF : Connected G ((X ∪ A) ∪ Pᶜ) := by
    intro f hf
    apply hA f
    intro e he
    rcases mem_union.mp he with he | he
    · rcases mem_union.mp he with he | he
      · exact hf e (mem_union_left _ (mem_union_left _ he))
      exact hs f (fun a ha => hf a (union_subset_union subset_union_left Subset.rfl ha)) e he
    exact hf e (mem_union_left _ (mem_union_right _ he))
  have hd : Connected G (insert d (X ∪ A) ∪ ∅) := by
    apply connected_mono hA
    intro e he
    simp only [mem_union,mem_singleton,mem_insert] at he ⊢
    tauto
  obtain ⟨e,he,_,_,hc⟩ := transfer_edge (Subset.refl (X ∪ A)) hF hd (by simpa)
  rw [union_assoc] at hc
  have hle : (∑ a ∈ A ∪ insert e (∅ : Finset E), w a) ≤
      (∑ a ∈ A, w a) + ∑ a ∈ insert e (∅ : Finset E), w a :=
    (le_add_of_nonneg_right (sum_nonneg fun a _ => hw a)).trans_eq sum_union_inter
  have he' : w e ≤ t := not_lt.mp (mt (hp e).mpr (mem_compl.mp he))
  rw [sum_insert (show e ∉ (∅ : Finset E) by simp),sum_empty,add_zero] at hle
  exact (fee_le hall hc).trans (by linarith only [he',hle])

variable [Fintype W] [DecidableEq W] [DecidableEq V] [Fintype I] {g : E → V × V}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {c : (E → Bool) → ℝ}
    {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {i : I}

namespace BalancedTest
variable (h : BalancedTest g u r s w c ρ p x H) (hall : Connected G univ)
    (hg : ∀ Y, Connected G Y ↔ Away g u Y) (hi : 0 < p i)
    (ht : 0 ≤ t) (hp : ∀ e, e ∈ P ↔ t < w e)
include h hall hg hi

omit [Fintype W] [DecidableEq W] in
/-- A repair edge has no individual credit. On each other edge
the price is an upper bound on its credit. -/
theorem credit_cap (d : E) :
    (∑ e ∈ H i \ {d}, w e) - (∑ b, fee G w (color (x i) b ∪ {d})) ≤
      if d ∈ H i then 0 else w d := by
  obtain ⟨F,hF,hc⟩ := repair_over hall h.prices.1 {d} (x i)
  simp only [sum_singleton,union_comm ({d} : Finset E)] at hc
  have hh := h.cheapest i hi F fun b => (hg _).mp (hF b)
  rw [sdiff_singleton_eq_erase]
  split_ifs with hd
  · linarith only [hc,hh,sum_erase_add (H i) w hd]
  rw [erase_eq_of_not_mem hd]
  linarith only [hc,hh]

include ht hp

/-- For each edge that is not a repair, the threshold of its
credit equals the threshold of its best monochrome cut. -/
theorem critical_credit :
    d ∈ criticalEdges G (x i) P \ H i ↔
      t < (∑ e ∈ H i \ {d}, w e) - ∑ b, fee G w (color (x i) b ∪ {d}) := by
  by_cases hd : d ∈ H i
  · have hle := h.credit_cap hall hg hi d
    rw [if_pos hd] at hle
    exact iff_of_false (fun h' => (mem_sdiff.mp h').2 hd) (not_lt.mpr (hle.trans ht))
  rw [mem_sdiff,and_iff_left hd]
  constructor
  · intro h'
    obtain ⟨_,f,hf,hc⟩ := mem_filter.mp h'
    obtain ⟨a,_,ha,_,hs⟩ := free_repair_cut hall (fun b => (hg _).mpr (h.away i b))
      (mem_singleton_self d) f hf (fun _ h' => (hc _ h').2) (by simp [hd]) w
    exact ((hp a).mp (hc a ha).1).trans_le hs
  intro he
  refine Classical.byContradiction fun hn => ?_
  have hs (b) : Spans G (color (x i) b ∪ Pᶜ) {d} := by
    intro f hf e he'
    rw [mem_singleton.mp he']
    by_contra hne
    refine hn (mem_filter.mpr ⟨by_contra fun h' => hne (hf _
      (mem_union_right _ (mem_compl.mpr h'))),f,hne,?_⟩)
    have hc (a) (ha : f (G a).1 ≠ f (G a).2) : a ∈ P ∧ x i a ≠ b := by
      have hna : a ∉ color (x i) b ∪ Pᶜ := fun h' => ha (hf _ h')
      simpa [color,ne_eq,and_comm] using hna
    intro a ha
    exact ⟨(hc a ha).1,(show ∀ x y z : Bool, x ≠ z → y ≠ z → x = y by decide)
      _ _ b (hc a ha).2 (hc d hne).2⟩
  obtain ⟨D,hD,hc⟩ := repair_over hall h.prices.1 ∅ (x i)
  have hle := (h.cheapest i hi D (fun b => (hg _).mp (hD b))).trans hc
  simp only [sum_empty,empty_union,zero_add,Fintype.sum_bool] at hle
  rw [sdiff_singleton_eq_erase,erase_eq_of_not_mem hd,Fintype.sum_bool] at he
  have heq : color (x i) (x i d) ∪ {d} = color (x i) (x i d) :=
    union_eq_left.mpr (singleton_subset_iff.mpr (by simp [color]))
  have hb := connection_saving hall h.prices.1 ht hp (hs (!x i d))
  cases h' : x i d <;> rw [h'] at heq hb <;> rw [heq] at he <;>
    simp only [Bool.not_false,Bool.not_true] at hb <;> linarith only [he,hle,hb]

/-- An edge outside a cheapest repair can replace one repair
above the level exactly when its individual credit is above it. -/
theorem credit_exchange :
    t < (∑ e ∈ H i \ {d}, w e) - (∑ b, fee G w (color (x i) b ∪ {d})) ↔
    d ∉ H i ∧ ∃ a ∈ H i ∩ P, ∀ b, Connected G (color (x i) b ∪ ((H i).erase a ∪ {d})) := by
  constructor
  · intro hc
    obtain ⟨hk,hd⟩ := mem_sdiff.mp ((h.critical_credit hall hg hi ht hp).mpr hc)
    obtain ⟨_,f,hf,hcut⟩ := mem_filter.mp hk
    obtain ⟨a,ha,he,hj,_⟩ := free_repair_cut hall (fun b => (hg _).mpr (h.away i b))
      (mem_singleton_self d) f hf (fun _ h' => (hcut _ h').2) (by simp [hd]) w
    exact ⟨hd,a,mem_inter.mpr ⟨(mem_sdiff.mp ha).1,(hcut _ he).1⟩,hj⟩
  rintro ⟨hd,a,ha,hj⟩
  have hm := free_repair_le hall hj {d} w
  have hu : ((H i).erase a ∪ {d}) \ {d} = (H i).erase a := by
    ext e
    simp only [mem_sdiff,mem_union,mem_erase,mem_singleton]
    have hh : e ∈ H i → e ≠ d := fun he he' => hd (he' ▸ he)
    tauto
  rw [hu] at hm
  rw [sdiff_singleton_eq_erase,erase_eq_of_not_mem hd]
  linarith only [hm,(hp a).mp (mem_inter.mp ha).2,sum_erase_add (H i) w (mem_inter.mp ha).1]

end BalancedTest

#print axioms BalancedTest.critical_credit
#print axioms BalancedTest.credit_exchange
#print axioms BalancedTest.credit_cap

end
end RailBridge.Paired
