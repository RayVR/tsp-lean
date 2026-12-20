import PortWide
import PortPaste

/-!
# Charges on each shore of a two-edge cut

Split at a cut of size two.
The shore without the root uses a boundary port as its root.
-/

namespace RailBridge.Ports
open Finset

variable {P J : Type} [DecidableEq P]
  {A : Finset P} {v t : P → P} {M : J → Finset P} {r x y : P}


private theorem orient (h : Frame A v t M) (r : P)
    (hn : ¬ ∀ f, varies A v f → (out A v t f).card ≠ 2) :
    ∃ f x y, f (v r) = true ∧ out A v t f = {x,y} ∧ x ≠ y ∧ r ≠ y := by
  push_neg at hn
  obtain ⟨g,_,hg⟩ := hn
  obtain ⟨f,hf,hf2⟩ : ∃ f : P → Bool, f (v r) = true ∧ (out A v t f).card = 2 := by
    cases e : g (v r)
    · refine ⟨fun u => !g u, by simp [e], ?_⟩
      rw [h.out_not, card_image_of_injOn, hg]
      intro p hp q hq he
      exact (h.inv p (mem_filter.mp hp).1).symm.trans
        ((congrArg t he).trans (h.inv q (mem_filter.mp hq).1))
    · exact ⟨g,e,hg⟩
  obtain ⟨x,y,hne,ho⟩ := card_eq_two.mp hf2
  by_cases e : r = y
  · exact ⟨f,y,x,hf,ho.trans (pair_comm x y),hne.symm,e.symm ▸ hne.symm⟩
  · exact ⟨f,x,y,hf,ho,hne,e⟩

private theorem smaller (h : Frame A v t M) {f : P → Bool}
    (ho : out A v t f = {x,y}) :
    (A.filter fun p => f (v p) = true) ⊂ A := by
  have hx := mem_filter.mp (show x ∈ out A v t f by simp [ho])
  refine ⟨filter_subset _ _, fun hin => ?_⟩
  have hf := (mem_filter.mp (hin (h.closed x hx.1))).2
  simp [hx.2.2] at hf

/-- One system of charges works for all the matchings and all partitions. -/
theorem Frame.charges (h : Frame A v t M) (hr : r ∈ A)
    (hd : ∀ u, (A.filter fun p => v p = u).card ≤ 3) :
    ∃ a : P → ℕ, Charge A v t M r a := by
  induction A using strongInductionOn generalizing t r with
  | _ A ih =>
    by_cases hw : ∀ f, varies A v f → (out A v t f).card ≠ 2
    · exact h.charge_wide hr hd hw
    obtain ⟨f,x,y,hf,ho,hne,hry⟩ := orient h r hw
    have hx := mem_filter.mp (show x ∈ out A v t f by simp [ho])
    have hy := mem_filter.mp (show y ∈ out A v t f by simp [ho])
    have htne : t x ≠ t y := fun e => hne ((h.inv x hx.1).symm.trans
      ((congrArg t e).trans (h.inv y hy.1)))
    have hno : out A v t (fun u => !f u) = {t x,t y} := by
      simp [h.out_not,ho]
    have sub (g : P → Bool) (u) :
        ((A.filter fun p => g (v p) = true).filter fun p => v p = u).card ≤ 3 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ A))).trans (hd u)
    apply h.paste hr f hf ho hne hry
    · exact ih _ (smaller h ho) (h.splice_side f ho hne)
        (mem_filter.mpr ⟨hr,hf⟩) (sub f)
    · exact ih _ (smaller h hno) (h.splice_side _ hno htne)
        (mem_filter.mpr ⟨h.closed x hx.1,by simp [hx.2.2]⟩) (sub (fun u => !f u))

#print axioms Frame.charges

end RailBridge.Ports
