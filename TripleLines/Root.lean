import TripleLines.Budget

/-!
# The split inequality for all prices

Add the root as a singleton and its four edges to the paid set.
Only these four edges need protection. A reserve of four edges
on each nonzero test gives this protection at every root.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {k : E → Fin 4} {w : E → ℝ}

theorem root_rank_of_protected (hg : Quartic g) (hp : Proper g k) (r : V)
    (ht : ∀ {Y : Type} [DecidableEq Y] (P : Finset E) (f : Fin 3 × Bool → Option V → Y),
      (∀ i e, e ∈ color (cut k i.1) i.2 ∨ e ∉ P → f i (g e).1 = f i (g e).2) →
      2 * (∑ i, deficit (f i)) ≤ (P \ Paired.star g none).card) :
    EdgeRank (interior g r) (fun _ : Fin 3 => 1/3) (cut k) := by
  intro P f hf
  let Q := P ∪ Paired.star g none
  let L := clusters (interior g r) Pᶜ univ
  let l := HalfCuts.label L
  have hflat : Flat g Qᶜ (Option.map l) := by
    intro e he
    have hP := (not_or.mp (mt mem_union.mpr (mem_compl.mp he))).1
    have hS := (not_or.mp (mt mem_union.mpr (mem_compl.mp he))).2
    have h : l (interior g r e).1 = l (interior g r e).2 :=
      free_labels (interior g r) P e (mem_compl.mpr hP)
    rcases hu : g e with ⟨_|a,_|b⟩ <;> simp [Paired.star,hu,Paired.interior] at hS h ⊢
    exact h
  choose a ha hcount using fun i : Fin 3 × Bool =>
    extend_root (even_color (hp.parity i.1) hg i.2) (two_at_star hp none i.1 i.2)
      (respects_free (f := f i) (P := P) (a := interior g r) (hf i))
  have hb := ht Q a (by
    intro i e h
    rcases h with h|h
    · exact (ha i).1 _ h
    exact (ha i).2 _ _ (hflat e (mem_compl.mpr h)))
  simp only [hcount] at hb
  have h : 2 * (∑ i, deficit (f i)) ≤ P.card :=
    hb.trans (card_le_card (fun e he =>
      (mem_union.mp (mem_sdiff.mp he).1).resolve_right (mem_sdiff.mp he).2))
  have h' : (2:ℝ) * (∑ i, ((deficit (f i) : ℕ) : ℝ)) ≤ P.card := by exact_mod_cast h
  rw [← mul_sum,sum_const,nsmul_eq_mul]
  unfold deficit at h'
  linarith only [h']

theorem Reserve.root_rank (ht : Reserve g k) (hg : Quartic g) (hp : Proper g k) (r : V) :
    EdgeRank (interior g r) (fun _ : Fin 3 => 1/3) (cut k) := by
  apply root_rank_of_protected hg hp r
  intro Y _ P f hf
  have hb := ht P f hf
  have he := card_sdiff_add_card_inter P (Paired.star g none)
  have hc : (P ∩ Paired.star g none).card ≤ 4 :=
    (card_le_card inter_subset_right).trans_eq (hg.degree _)
  omega

theorem Reserve.split_prices (ht : Reserve g k) (hg : Quartic g) (hp : Proper g k) (r : V)
    (hw : ∀ e, 0 ≤ w e)
    (C : V → (E → Bool) → ℝ) (hC : ∀ v, StarPrice (Paired.star g (some v)) (C v)) :
    ∃ (a : Fin 4 → E) (x : Fin 3 → E → Bool) (H : Fin 3 → Finset E),
      Ports g a ∧ (∀ j, Parity g (x j)) ∧ (∀ j, cutState (x j ∘ a) = j.succ) ∧
      (∀ j v b, Connected (interior g v) (color (x j) b ∪ H j)) ∧
      (∑ j, (6 * (∑ e ∈ H j, w e) + (∑ v, C v (x j)) - ∑ e, w e)) ≤ 0 := by
  obtain ⟨H,hH,hcost⟩ := (ht.root_rank hg hp r).repair hg (fun _ => by norm_num) hw
  rw [← mul_sum] at hcost
  exact split_of_repair hp hH (w := w) (by linarith only [hcost]) C hC

#print axioms root_rank_of_protected
#print axioms Reserve.root_rank
#print axioms Reserve.split_prices

end
end RailBridge.PairRank
