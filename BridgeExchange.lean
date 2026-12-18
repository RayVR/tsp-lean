import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cost to connect a graph

A minimum completion satisfies a supermodular inequality.
The exchange moves an edge of one completion to the other.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E]

def Connected (ends : E → V × V) (X : Finset E) : Prop :=
  ∀ f : V → Bool, (∀ e ∈ X, f (ends e).1 = f (ends e).2) →
    ∀ i j, f i = f j

private def completions (ends : E → V × V) (X : Finset E) : Finset (Finset E) :=
  by
    classical
    exact Finset.univ.powerset.filter fun F => Connected ends (X ∪ F)

private def cost (w : E → ℝ) (F : Finset E) : ℝ := ∑ e ∈ F, w e

def fee (ends : E → V × V) (w : E → ℝ) (X : Finset E) : ℝ :=
  if h : (completions ends X).Nonempty then
    (completions ends X).inf' h (cost w)
  else 0

omit [Fintype E] [DecidableEq E] in
theorem connected_mono {ends : E → V × V} {X Y : Finset E}
    (hX : Connected ends X) (hXY : X ⊆ Y) : Connected ends Y := by
  intro f hf i j
  exact hX f (fun e he => hf e (hXY he)) i j

private theorem completion_nonempty {ends : E → V × V} {X : Finset E}
    (hall : Connected ends Finset.univ) : (completions ends X).Nonempty := by
  refine ⟨Finset.univ, ?_⟩
  simp only [completions, mem_filter, mem_powerset, subset_univ, true_and]
  exact connected_mono hall (by simp)

theorem fee_attained {ends : E → V × V} {w : E → ℝ} {X : Finset E}
    (hall : Connected ends Finset.univ) :
    ∃ F : Finset E, Connected ends (X ∪ F) ∧ fee ends w X = ∑ e ∈ F, w e := by
  classical
  have hne := completion_nonempty (X := X) hall
  obtain ⟨F, hF, hmin⟩ := Finset.exists_mem_eq_inf' hne (cost w)
  refine ⟨F, ?_, ?_⟩
  · exact (Finset.mem_filter.mp hF).2
  · rw [fee, dif_pos hne]
    exact hmin

theorem fee_le {ends : E → V × V} {w : E → ℝ} {X F : Finset E}
    (hall : Connected ends Finset.univ) (hF : Connected ends (X ∪ F)) :
    fee ends w X ≤ ∑ e ∈ F, w e := by
  classical
  have hne := completion_nonempty (X := X) hall
  rw [fee, dif_pos hne]
  apply Finset.inf'_le
  simp [completions, hF]

theorem fee_zero {ends : E → V × V} {w : E → ℝ} {X : Finset E}
    (hX : Connected ends X) (hw : ∀ e, 0 ≤ w e) : fee ends w X = 0 := by
  classical
  have hmem : ∅ ∈ completions ends X := by
    simp [completions, hX]
  have hne : (completions ends X).Nonempty := ⟨∅, hmem⟩
  apply le_antisymm
  · rw [fee, dif_pos hne]
    simpa [cost] using Finset.inf'_le (cost w) hmem
  · rw [fee, dif_pos hne]
    apply Finset.le_inf'
    intro F hF
    exact Finset.sum_nonneg fun e _ => hw e

private def Joins (ends : E → V × V) (X : Finset E) (e : E) : Prop :=
  ∀ f : V → Bool, (∀ p ∈ X, f (ends p).1 = f (ends p).2) →
    f (ends e).1 = f (ends e).2

omit [Fintype E] [DecidableEq E] in
private theorem bool_xor_eq_of_eq_of_eq {a b c d : Bool}
    (hab : a = b) (hcd : c = d) : (a ^^ c) = (b ^^ d) := by
  subst b
  subst d
  rfl

omit [Fintype E] [DecidableEq E] in
private theorem bool_xor_eq_of_ne_of_ne {a b c d : Bool}
    (hab : a ≠ b) (hcd : c ≠ d) : (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

omit [Fintype E] [DecidableEq E] in
private theorem bool_xor_ne_of_ne_of_eq {a b c d : Bool}
    (hab : a ≠ b) (hcd : c = d) : (a ^^ c) ≠ (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

omit [Fintype E] [DecidableEq E] in
private theorem bool_eq_of_xor_eq_of_eq {a b c d : Bool}
    (hxor : (a ^^ c) = (b ^^ d)) (hcd : c = d) : a = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

omit [Fintype E] in
private theorem invariant_union {ends : E → V × V} {X Y : Finset E} {f : V → Bool}
    (hX : ∀ e ∈ X, f (ends e).1 = f (ends e).2)
    (hY : ∀ e ∈ Y, f (ends e).1 = f (ends e).2) :
    ∀ e ∈ X ∪ Y, f (ends e).1 = f (ends e).2 := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact hX e he
  · exact hY e he

omit [Fintype E] [DecidableEq E] in
private theorem invariant_mono {ends : E → V × V} {X Y : Finset E} {f : V → Bool}
    (hXY : X ⊆ Y) (hY : ∀ e ∈ Y, f (ends e).1 = f (ends e).2) :
    ∀ e ∈ X, f (ends e).1 = f (ends e).2 :=
  fun e he => hY e (hXY he)

omit [Fintype E] in
private theorem exists_minimal_join {ends : E → V × V} {X F : Finset E} {e : E}
    (hF : Connected ends (X ∪ F)) :
    ∃ P : Finset E, P ⊆ F ∧ Joins ends (X ∪ P) e ∧
      ∀ Q ⊆ F, Joins ends (X ∪ Q) e → P.card ≤ Q.card := by
  classical
  let C := F.powerset.filter fun P => Joins ends (X ∪ P) e
  have hjoinF : Joins ends (X ∪ F) e := by
    intro f hf
    exact hF f hf _ _
  have hFmem : F ∈ C := by simp [C, hjoinF]
  have hne : C.Nonempty := ⟨F, hFmem⟩
  obtain ⟨P, hPmem, hPmin⟩ := Finset.exists_mem_eq_inf' hne Finset.card
  refine ⟨P, Finset.mem_powerset.mp (Finset.mem_filter.mp hPmem).1,
    (Finset.mem_filter.mp hPmem).2, ?_⟩
  intro Q hQF hQ
  rw [← hPmin]
  exact Finset.inf'_le _ (by simp [C, hQF, hQ])

omit [Fintype E] in
private theorem transfer_edge {ends : E → V × V}
    {X Y F G : Finset E} {e : E} (hXY : X ⊆ Y)
    (hF : Connected ends (X ∪ F))
    (hG : Connected ends ((insert e Y) ∪ G))
    (hYG : ¬ Connected ends (Y ∪ G)) :
    ∃ p ∈ F, p ∉ G ∧
      Connected ends ((insert e X) ∪ (F.erase p)) ∧
      Connected ends (Y ∪ insert p G) := by
  classical
  simp only [Connected] at hYG
  push_neg at hYG
  obtain ⟨f, hfYG, a, b, hab⟩ := hYG
  have hfe : f (ends e).1 ≠ f (ends e).2 := by
    intro he
    have hall : ∀ q ∈ insert e Y ∪ G, f (ends q).1 = f (ends q).2 := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact he
        · exact hfYG q (Finset.mem_union_left _ hq)
      · exact hfYG q (Finset.mem_union_right _ hq)
    exact hab (hG f hall a b)
  obtain ⟨P, hPF, hPjoin, hPmin⟩ := exists_minimal_join hF
  have hfX : ∀ q ∈ X, f (ends q).1 = f (ends q).2 :=
    invariant_mono (hXY.trans Finset.subset_union_left) hfYG
  have hcross : ∃ p ∈ P, f (ends p).1 ≠ f (ends p).2 := by
    by_contra hn
    push_neg at hn
    exact hfe (hPjoin f (invariant_union hfX hn))
  obtain ⟨p, hpP, hfp⟩ := hcross
  have hpF : p ∈ F := hPF hpP
  have hpG : p ∉ G := by
    intro hp
    exact hfp (hfYG p (Finset.mem_union_right _ hp))
  have hpY : p ∉ Y := by
    intro hp
    exact hfp (hfYG p (Finset.mem_union_left _ hp))
  have hsmall : ¬ Joins ends (X ∪ P.erase p) e := by
    intro hj
    have hle := hPmin (P.erase p) (Finset.Subset.trans (Finset.erase_subset _ _) hPF) hj
    exact (not_lt_of_ge hle) (Finset.card_erase_lt_of_mem hpP)
  simp only [Joins] at hsmall
  push_neg at hsmall
  obtain ⟨h, hh, hhe⟩ := hsmall
  have hhp : h (ends p).1 ≠ h (ends p).2 := by
    intro hp
    apply hhe
    apply hPjoin h
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact hh q (Finset.mem_union_left _ hq)
    · by_cases hqp : q = p
      · simpa [hqp] using hp
      · exact hh q (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hqp, hq⟩))
  have hfirst : Connected ends ((insert e X) ∪ F.erase p) := by
    intro g hg i j
    have hgX : ∀ q ∈ X, g (ends q).1 = g (ends q).2 := by
      intro q hq
      exact hg q (Finset.mem_union_left _ (Finset.mem_insert_of_mem hq))
    have hge : g (ends e).1 = g (ends e).2 :=
      hg e (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have hgFerase : ∀ q ∈ F.erase p, g (ends q).1 = g (ends q).2 :=
      fun q hq => hg q (Finset.mem_union_right _ hq)
    have hgp : g (ends p).1 = g (ends p).2 := by
      by_contra hgp
      let k : V → Bool := fun v => h v ^^ g v
      have hkXP : ∀ q ∈ X ∪ P, k (ends q).1 = k (ends q).2 := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq | hq
        · exact bool_xor_eq_of_eq_of_eq (hh q (Finset.mem_union_left _ hq)) (hgX q hq)
        · by_cases hqp : q = p
          · subst q
            exact bool_xor_eq_of_ne_of_ne hhp hgp
          · exact bool_xor_eq_of_eq_of_eq
              (hh q (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hqp, hq⟩)))
              (hgFerase q (Finset.mem_erase.mpr ⟨hqp, hPF hq⟩))
      have hke := hPjoin k hkXP
      exact (bool_xor_ne_of_ne_of_eq hhe hge) hke
    exact hF g (invariant_union hgX (fun q hq => by
      by_cases hqp : q = p
      · simpa [hqp] using hgp
      · exact hgFerase q (Finset.mem_erase.mpr ⟨hqp, hq⟩))) i j
  have hsecond : Connected ends (Y ∪ insert p G) := by
    intro g hg i j
    have hgY : ∀ q ∈ Y, g (ends q).1 = g (ends q).2 :=
      fun q hq => hg q (Finset.mem_union_left _ hq)
    have hgp : g (ends p).1 = g (ends p).2 :=
      hg p (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hgG : ∀ q ∈ G, g (ends q).1 = g (ends q).2 :=
      fun q hq => hg q (Finset.mem_union_right _ (Finset.mem_insert_of_mem hq))
    by_cases hge : g (ends e).1 = g (ends e).2
    · exact hG g (invariant_union (fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hge
        · exact hgY q hq) hgG) i j
    · let k : V → Bool := fun v => f v ^^ g v
      have hkall : ∀ q ∈ insert e Y ∪ G, k (ends q).1 = k (ends q).2 := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq | hq
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · exact bool_xor_eq_of_ne_of_ne hfe hge
          · exact bool_xor_eq_of_eq_of_eq
              (hfYG q (Finset.mem_union_left _ hq)) (hgY q hq)
        · exact bool_xor_eq_of_eq_of_eq
            (hfYG q (Finset.mem_union_right _ hq)) (hgG q hq)
      have hkp := hG k hkall (ends p).1 (ends p).2
      exact (hfp (bool_eq_of_xor_eq_of_eq hkp hgp)).elim
  exact ⟨p, hpF, hpG, hfirst, hsecond⟩

private theorem fee_insert {ends : E → V × V} {w : E → ℝ}
    (hall : Connected ends Finset.univ) {X Y : Finset E} (hXY : X ⊆ Y) (e : E) :
    fee ends w (insert e X) + fee ends w Y ≤
      fee ends w X + fee ends w (insert e Y) := by
  obtain ⟨F, hF, hfeeF⟩ := fee_attained (ends := ends) (w := w) (X := X) hall
  obtain ⟨G, hG, hfeeG⟩ := fee_attained
    (ends := ends) (w := w) (X := insert e Y) hall
  by_cases hYG : Connected ends (Y ∪ G)
  · have hFe : Connected ends (insert e X ∪ F) :=
      connected_mono hF (by intro q hq; simp_all)
    have hleft := fee_le (ends := ends) (w := w) hall hFe
    have hright := fee_le (ends := ends) (w := w) hall hYG
    linarith

  · obtain ⟨p, hpF, hpG, hfirst, hsecond⟩ :=
      transfer_edge hXY hF hG hYG
    have hleft := fee_le (ends := ends) (w := w) hall hfirst
    have hright := fee_le (ends := ends) (w := w) hall hsecond
    have hcost : (∑ q ∈ F.erase p, w q) + (∑ q ∈ insert p G, w q) =
        (∑ q ∈ F, w q) + ∑ q ∈ G, w q := by
      rw [Finset.sum_insert hpG]
      calc
        (∑ q ∈ F.erase p, w q) + (w p + ∑ q ∈ G, w q) =
            ((∑ q ∈ F.erase p, w q) + w p) + ∑ q ∈ G, w q := by ring
        _ = (∑ q ∈ F, w q) + ∑ q ∈ G, w q := by
          rw [F.sum_erase_add w hpF]
    linarith

theorem fee_union {ends : E → V × V} {w : E → ℝ}
    (hall : Connected ends Finset.univ) (X Y Z : Finset E) (hXY : X ⊆ Y) :
    fee ends w (X ∪ Z) + fee ends w Y ≤
      fee ends w X + fee ends w (Y ∪ Z) := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert e Z he ih =>
      have hsubset : X ∪ Z ⊆ Y ∪ Z := Finset.union_subset_union hXY (Subset.rfl)
      have hone := fee_insert (ends := ends) (w := w) hall hsubset e
      rw [Finset.union_insert, Finset.union_insert]
      linarith

#print axioms RailBridge.fee_attained
#print axioms RailBridge.fee_le
#print axioms RailBridge.fee_zero
#print axioms RailBridge.fee_union

end

end RailBridge
