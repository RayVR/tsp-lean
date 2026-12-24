import TurnSupport

/-!
# Two consecutive turns in an even change

The other edges of the change can have small total price. At both
turns the comparison can omit a second edge. The prices above the
other edges then have to satisfy the same bound at each level.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → V × V} {G : E → W × W} {v t u : V} {d e f : E} {F : Finset E}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ : ℝ} {Y : E → Bool}

variable {n : ℕ} (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card V)
    (hn : Fintype.card V ≤ n + 1) (hg : Quartic g) (hl : ∀ d, (g d).1 ≠ (g d).2)
    (h6 : SixCuts g) (h : BalancedTest g u r s w (fun y => ∑ a, C a y) ρ p x H)
    (hs : TightStars g {u} C p x) (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hC : ∀ a, StarPrice (star g a) (C a)) (h0 : C u = fun _ => 0)
    (P : PairCharges g u C) (hm : ∀ a, ∃ m : Fin 3, ∀ j, j ≠ m → P.a a j ≤ 0)
    (hy : Parity g Y) (ho : ∀ a ∈ star g u, Y a = false)
    (hc : 10 * (∑ a ∈ F, w a) < 3 * (6 * ρ - 1))
include ih h4 hn hg hl h6 h hs hr hi hC h0 P hm hy ho hc

/-- A second turn permits the omission of its outer edge.
Only the prices off the three edges enter the condition on F. -/
theorem BalancedTest.next_turn
    (hv : color Y true ∩ star g v = {d,e}) (ht : color Y true ∩ star g t = {e,f})
    (hde : d ≠ e) (hef : e ≠ f) (hdf : d ≠ f)
    (hF : color Y true ⊆ insert d (insert e (insert f F)))
    (hmark : ∀ a, a ≠ v → ∀ j, 0 < P.a a j → Y (P.d a 0) = Y (P.d a j.succ)) :
    0 < C v (fun _ => false) + 2 * C v Y ∧ sep p x d e = 2/3 ∧
      ∀ a, ∀ j, 0 < P.a a j → Y (P.d a 0) = Y (P.d a j.succ) := by
  obtain ⟨b,hb,hb'⟩ := hg.outside_turn hv hde
  obtain ⟨c,hc',hcY⟩ := hg.outside_turn ht hef
  have hd := mem_inter.mp (show d ∈ color Y true ∩ star g v by simp [hv])
  have he := mem_inter.mp (show e ∈ color Y true ∩ star g v by simp [hv])
  have he' := mem_inter.mp (show e ∈ color Y true ∩ star g t by simp [ht])
  have hf := mem_inter.mp (show f ∈ color Y true ∩ star g t by simp [ht])
  have hdY := (mem_filter.mp hd.1).2
  have heY := (mem_filter.mp he.1).2
  have hfY := (mem_filter.mp hf.1).2
  have hvu : v ≠ u := fun h => (by decide : true ≠ false) (hdY.symm.trans (ho _ (h ▸ hd.2)))
  have htv : t ≠ v := by
    rintro rfl
    have hh := mem_inter.mpr hf
    simp [hv,hdf.symm,hef.symm] at hh
  have hp := h.floor.turn_remainder ih h4 hn hg hl h6 hr hi hC h0 P hm hy ho hvu hd.2 hdY
    hb hb' hmark (L := w f) (.inr ⟨t,htv,e,f,c,he'.2,hf.2,hc',hef,heY,hfY,hcY,
      fun hn => (hn he.2).elim,fun _ => le_rfl⟩)
  have hsub : (color Y true \ star g v).erase f ⊆ F := by
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
    simpa [hne,show a ≠ d from fun h => ha' (h.symm ▸ hd.2),
      show a ≠ e from fun h => ha' (h.symm ▸ he.2)] using hF ha
  have hf' : f ∈ color Y true \ star g v := mem_sdiff.mpr ⟨hf.1,fun hh => by
    have hh' := mem_inter.mpr ⟨hf.1,hh⟩
    simp [hv,hdf.symm,hef.symm] at hh'⟩
  have hcost := sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun a _ _ => h.prices.1 a)
  have hpos : 0 < C v (fun _ => false) + 2 * C v Y := by
    linarith only [hp,hc,hcost,le_max_right (w d) (w f),add_sum_erase _ w hf']
  refine ⟨hpos,hs.turn_sep h.even hvu hy hd.2 he.2 hb hde hdY heY hb' hpos,?_⟩
  intro a j hj
  by_cases ha : a = v
  · subst a
    exact by_contra fun hn => not_le.mpr hpos (P.changed_mark hm hy hj hn)
  exact hmark a ha j hj


/-- A change of just one positive pair at the first turn is impossible.
At each level above the remaining edges, either no edge is paid or
both outer edges are paid. If the middle edge is free, the two outer
edges require joint agreement of probability at least twice the repair rate. -/
theorem BalancedTest.consecutive_turns
    (hG : ∀ X, Connected G X ↔ Away g u X) (hK : EvenState G (color Y true))
    (hv : color Y true ∩ star g v = {d,e}) (ht : color Y true ∩ star g t = {e,f})
    (hde : d ≠ e) (hef : e ≠ f) (hdf : d ≠ f)
    (hF : color Y true ⊆ insert d (insert e (insert f F)))
    (hmark : ∀ a, a ≠ v → ∀ j, 0 < P.a a j → Y (P.d a 0) = Y (P.d a j.succ)) :
    0 < C v (fun _ => false) + 2 * C v Y ∧ 0 < C t (fun _ => false) + 2 * C t Y ∧
    sep p x d e = 2/3 ∧ sep p x e f = 2/3 ∧
    ∀ l : ℝ, 0 ≤ l → (∀ a ∈ F, w a ≤ l) →
      l < max (w d) (max (w e) (w f)) →
      w d = w f ∧ w e ≤ w d ∧ (w e < w d → sep p x d f ≤ 1 - 2 * ρ) := by
  obtain ⟨h1,hs1,hkeep⟩ := h.next_turn ih h4 hn hg hl h6 hs hr hi hC h0 P hm hy ho hc
    hv ht hde hef hdf hF hmark
  have ht' : color Y true ∩ star g t = {f,e} := ht.trans (pair_comm _ _)
  have hv' : color Y true ∩ star g v = {e,d} := hv.trans (pair_comm _ _)
  have hF' : color Y true ⊆ insert f (insert e (insert d F)) := by
    rwa [insert_comm f e,insert_comm f d,insert_comm e d]
  obtain ⟨h2,hs2,_⟩ := h.next_turn ih h4 hn hg hl h6 hs hr hi hC h0 P hm hy ho hc
    ht' hv' hef.symm hde.symm hdf.symm hF'
    (fun a _ => hkeep a)
  have hd := (mem_inter.mp (show d ∈ color Y true ∩ star g v by simp [hv])).1
  have he := (mem_inter.mp (show e ∈ color Y true ∩ star g v by simp [hv])).1
  have hf := (mem_inter.mp (show f ∈ color Y true ∩ star g t by simp [ht])).1
  refine ⟨h1,h2,hs1,by simpa only [sep,rate,diff,eq_comm] using hs2,?_⟩
  intro l hl' hlow hmax
  have hbound {a b c} (ha : a ∈ color Y true) (hb : b ∈ color Y true)
      (hne : a ≠ b) (hs : sep p x a b = 2/3)
      (hsu : color Y true ⊆ insert a (insert b (insert c F))) :
      w a ≤ max l (w c) := by
    by_contra! hh
    obtain ⟨z,hz,hza,hzb,hz'⟩ := h.other_paid hG hK ha hb hne
      (by linarith only [h.high,hs]) (le_max_of_le_left hl') hh
    have hz'' : z = c ∨ z ∈ F := by simpa [hza,hzb] using hsu hz
    rcases hz'' with rfl|hz''
    · exact not_lt.mpr (le_max_right _ _) hz'
    exact not_lt.mpr (le_max_of_le_left (hlow z hz'')) hz'
  have hd' := hbound hd he hde hs1 hF
  have hf' := hbound hf he hef.symm hs2 (c := d) hF'
  have he' := hbound he hd hde.symm (by simpa only [sep,rate,diff,eq_comm] using hs1)
    (c := f) (by rwa [insert_comm])
  have hld : l < w d := by
    by_contra! hn
    rw [max_eq_left hn] at hf'
    rw [max_eq_left hf'] at he'
    exact not_lt.mpr (max_le hn (max_le he' hf')) hmax
  rw [max_eq_right hld.le] at hf'
  have hlf : l < w f := by
    by_contra! hn
    rw [max_eq_left hn] at hd'
    exact not_lt.mpr hd' hld
  rw [max_eq_right hlf.le] at hd' he'
  refine ⟨le_antisymm hd' hf',he'.trans hf',fun hlt => ?_⟩
  by_contra! hsep
  obtain ⟨z,hz,hzd,hzf,hz'⟩ := h.other_paid hG hK hd hf hdf hsep
    (le_max_of_le_left hl') (max_lt hld hlt)
  have hz'' : z = e ∨ z ∈ F := by simpa [hzd,hzf] using hF hz
  rcases hz'' with rfl|hz''
  · exact not_lt.mpr (le_max_right _ _) hz'
  exact not_lt.mpr (le_max_of_le_left (hlow z hz'')) hz'

#print axioms BalancedTest.consecutive_turns

end
end RailBridge.Paired
