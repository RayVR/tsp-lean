import ManyPairs.ParityRates
import TerminalSearch.CutCost

/-!
# Completion of cut rates

Remove bridges and reduce each two-edge cut that contains a unit-rate edge.
The completed rates satisfy all edge cut inequalities.
-/

namespace RailBridge.Paired
open Finset Uniform Classical
open scoped symmDiff
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] in
private theorem cutSupport_xor (g : E → V × V) (f h : V → Bool) :
    cutSupport g (fun v ↦ f v ^^ h v) = cutSupport g f ∆ cutSupport g h := by
  ext e
  simp only [cutSupport, mem_filter, mem_univ, true_and, mem_symmDiff]
  cases f (g e).1 <;> cases f (g e).2 <;>
    cases h (g e).1 <;> cases h (g e).2 <;> decide

private def natCutWeight (g : E → V × V) (a : E → ℕ) (f : V → Bool) : ℕ :=
  ∑ e, a e * jump (f (g e).1) (f (g e).2)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem natCutWeight_eq_sum (g : E → V × V) (a : E → ℕ)
    (f : V → Bool) : natCutWeight g a f = ∑ e ∈ cutSupport g f, a e := by
  unfold natCutWeight cutSupport
  calc
    _ = ∑ e, if f (g e).1 ≠ f (g e).2 then a e else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases he : f (g e).1 = f (g e).2 <;> simp [he,jump]
    _ = _ := by rw [← sum_filter]

omit [Fintype V] [DecidableEq V] in
private theorem strip_singleton_cuts (g : E → V × V) (B : E → Prop)
    [DecidablePred B] (a : E → ℕ)
    (hB : ∀ e, B e → ∃ f : V → Bool, cutSupport g f = {e})
    (ha : ∀ e, B e → a e = 0) {f : V → Bool} {e : E}
    (he : e ∈ cutSupport g f) (hne : ¬ B e) :
    ∃ h : V → Bool, e ∈ cutSupport g h ∧
      (∀ d ∈ cutSupport g h, ¬ B d) ∧ natCutWeight g a f = natCutWeight g a h := by
  generalize hn : ((cutSupport g f).filter B).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
      by_cases hz : (cutSupport g f).filter B = ∅
      · refine ⟨f,he,?_,rfl⟩
        intro d hd hBd
        have : d ∈ (cutSupport g f).filter B := mem_filter.mpr ⟨hd,hBd⟩
        simp [hz] at this
      · obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr hz
        have hdcut : d ∈ cutSupport g f := (mem_filter.mp hd).1
        have hdB : B d := (mem_filter.mp hd).2
        have hde : d ≠ e := fun h ↦ hne (h ▸ hdB)
        obtain ⟨k,hk⟩ := hB d hdB
        let t : V → Bool := fun v ↦ f v ^^ k v
        have ht : cutSupport g t = (cutSupport g f).erase d := by
          rw [cutSupport_xor, hk]
          ext x
          by_cases hxd : x = d <;> simp [mem_symmDiff,hxd,hdcut]
        have het : e ∈ cutSupport g t := by
          rw [ht]
          exact mem_erase.mpr ⟨hde.symm,he⟩
        have hdn : d ∈ (cutSupport g f).filter B := mem_filter.mpr ⟨hdcut,hdB⟩
        have hlt : ((cutSupport g t).filter B).card < n := by
          rw [ht, filter_erase, card_erase_of_mem hdn, ← hn]
          exact Nat.sub_lt (card_pos.mpr ⟨d,hdn⟩) (by decide)
        have hweight : natCutWeight g a f = natCutWeight g a t := by
          rw [natCutWeight_eq_sum, natCutWeight_eq_sum, ht]
          exact (sum_erase (cutSupport g f) (ha d hdB)).symm
        obtain ⟨u,heu,hu,hwu⟩ := ih _ hlt het rfl
        exact ⟨u,heu,hu,hweight.trans hwu⟩

/-- Complete rates of one or two so that each crossing edge has at most half the cut rate. -/
theorem complete_rates (g : E → V × V) (b : E → ℕ)
    (hb : ∀ e, b e = 1 ∨ b e = 2) :
    ∃ a : E → ℕ, (∀ e, a e ≤ b e) ∧
      (∀ (f : V → Bool) (e : E), f (g e).1 ≠ f (g e).2 →
        2 * a e ≤ ∑ d, a d * jump (f (g d).1) (f (g d).2)) ∧
      (∀ e, a e = 0 → ∃ f : V → Bool,
        (univ.filter fun d ↦ f (g d).1 ≠ f (g d).2) = {e}) ∧
      (∀ e, a e < b e → 0 < a e → ∃ (d : E) (f : V → Bool),
        d ≠ e ∧ b d = 1 ∧
          (univ.filter fun t ↦ f (g t).1 ≠ f (g t).2) = {e,d}) := by
  let B (e : E) : Prop := ∃ f : V → Bool, cutSupport g f = {e}
  let L (e : E) : Prop := ∃ (d : E) (f : V → Bool), b d = 1 ∧ cutSupport g f = {e,d}
  let a (e : E) := if B e then 0 else if L e then 1 else b e
  have hbpos (e : E) : 0 < b e := by rcases hb e with h|h <;> omega
  have ha_le (e : E) : a e ≤ b e := by
    by_cases hBe : B e
    · simp [a,hBe]
    by_cases hLe : L e
    · simp only [a,hBe,if_false,hLe,if_true]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (hbpos e))
    · simp [a,hBe,hLe]
  have ha_zero (e : E) (hBe : B e) : a e = 0 := by simp [a,hBe]
  have ha_pos (e : E) (hBe : ¬ B e) : 0 < a e := by
    by_cases hLe : L e
    · simp [a,hBe,hLe]
    · simp [a,hBe,hLe,hbpos e]
  have hnotL_of_two (e : E) (hae : a e = 2) : ¬ L e := by
    intro hLe
    by_cases hBe : B e
    · simp [a,hBe] at hae
    · simp [a,hBe,hLe] at hae
  have hBspec : ∀ e, B e → ∃ f : V → Bool, cutSupport g f = {e} := fun e h ↦ h
  refine ⟨a,ha_le,?_,?_,?_⟩
  · intro f e he
    have hecut : e ∈ cutSupport g f := by simp [cutSupport,he]
    by_cases hBe : B e
    · simp [a,hBe]
    obtain ⟨h,heh,hcore,hweight⟩ :=
      strip_singleton_cuts g B a hBspec ha_zero hecut hBe
    let S := cutSupport g h
    change e ∈ S at heh
    change ∀ d ∈ S, ¬ B d at hcore
    have hsum : (∑ d, a d * jump (f (g d).1) (f (g d).2)) = ∑ d ∈ S, a d := by
      change natCutWeight g a f = _
      rw [hweight,natCutWeight_eq_sum]
    have hSnot : S ≠ {e} := by
      intro hs
      exact hBe ⟨h,hs⟩
    have hother : (S.erase e).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hz
      apply hSnot
      ext d
      by_cases hde : d = e
      · subst d
        exact iff_of_true heh (mem_singleton_self e)
      · have hdnot : d ∉ S := by
          intro hdS
          have : d ∈ S.erase e := mem_erase.mpr ⟨hde,hdS⟩
          simp [hz] at this
        simp [hde,hdnot]
    obtain ⟨d,hd⟩ := hother
    have hde : d ≠ e := (mem_erase.mp hd).1
    have hdS : d ∈ S := (mem_erase.mp hd).2
    have hdB : ¬ B d := hcore d hdS
    have hdpos : 0 < a d := ha_pos d hdB
    have hedsub : {e,d} ⊆ S := by
      intro x hx
      rw [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact heh
      · exact hdS
    by_cases hae : a e = 1
    · rw [hsum,hae]
      have hpair : (∑ x ∈ {e,d}, a x) ≤ ∑ x ∈ S, a x :=
        sum_le_sum_of_subset_of_nonneg hedsub (fun _ _ _ ↦ Nat.zero_le _)
      rw [sum_pair hde.symm] at hpair
      omega
    · have hae2 : a e = 2 := by
        have := ha_le e
        have := ha_pos e hBe
        rcases hb e with h|h <;> omega
      have hcard2 : 2 ≤ S.card := by
        have := card_le_card hedsub
        rw [card_pair hde.symm] at this
        exact this
      by_cases hlarge : 3 ≤ S.card
      · rw [hsum]
        have hbase : S.card ≤ ∑ d ∈ S, a d := by
          rw [card_eq_sum_ones]
          exact sum_le_sum (s := S) (fun d hdS ↦ (ha_pos d (hcore d hdS)))
        have hstrict : S.card < ∑ d ∈ S, a d := by
          rw [card_eq_sum_ones]
          apply sum_lt_sum (s := S) (fun d hdS ↦ (ha_pos d (hcore d hdS)))
          exact ⟨e,heh,by omega⟩
        omega
      · have hcard : S.card = 2 := by omega
        have hpair : S = {e,d} := by
          exact (eq_of_subset_of_card_le hedsub
            (by rw [hcard,card_pair hde.symm])).symm
        have hbe2 : b e = 2 := by
          have := ha_le e
          rcases hb e with h|h <;> omega
        have hbd2 : b d = 2 := by
          rcases hb d with hbd|hbd
          · exact (hnotL_of_two e hae2 ⟨d,h,hbd,hpair⟩).elim
          · exact hbd
        have hnotLd : ¬ L d := by
          intro hLd
          obtain ⟨c,k,hbc,hk⟩ := hLd
          have hce : c ≠ e := fun hce ↦ by rw [hce,hbe2] at hbc; omega
          have hcd : c ≠ d := fun hcd ↦ by rw [hcd,hbd2] at hbc; omega
          apply hnotL_of_two e hae2
          refine ⟨c,fun v ↦ h v ^^ k v,hbc,?_⟩
          rw [cutSupport_xor]
          change cutSupport g h ∆ cutSupport g k = {e,c}
          rw [show cutSupport g h = {e,d} from hpair, hk]
          ext x
          simp only [mem_symmDiff,mem_insert,mem_singleton]
          by_cases hxe : x = e
          · subst x
            simp [hde.symm,hce.symm]
          by_cases hxd : x = d
          · subst x
            simp [hde,hcd.symm]
          by_cases hxc : x = c
          · subst x
            simp [hce,hcd]
          simp [hxe,hxd,hxc]
        have had2 : a d = 2 := by simp [a,hdB,hnotLd,hbd2]
        rw [hsum,hpair,sum_pair hde.symm,hae2,had2]
  · intro e hae
    by_cases hBe : B e
    · simpa [B,cutSupport] using hBe
    exact ((ha_pos e hBe).ne' hae).elim
  · intro e hlt hpos
    have hBe : ¬ B e := by
      intro h
      rw [ha_zero e h] at hpos
      omega
    have hLe : L e := by
      by_cases hLe : L e
      · exact hLe
      simp [a,hBe,hLe] at hlt
    obtain ⟨d,f,hbd,hcut⟩ := hLe
    have hde : d ≠ e := by
      intro h
      subst d
      have hbridge : B e := by
        refine ⟨f,?_⟩
        simpa using hcut
      exact hBe hbridge
    exact ⟨d,f,hde,hbd,hcut⟩

#print axioms complete_rates

end
end RailBridge.Paired
