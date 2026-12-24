import BranchRows.SixGraph

namespace RailBridge.Branch

open Finset Paired
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}

theorem graphSix_away
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (r : B) (u : Hub) (x : (B × Cell) ⊕ E → Bool)
    (H : Finset ((B × Cell) ⊕ E)) (c : Bool)
    (hbase : Away (baseSix a) r
      (univ.filter fun e => Sum.inr e ∈ color x c ∪ H))
    (hacross : ∀ b, b ≠ r → ∀ f : Hub → Bool,
      (∀ i, Sum.inl (b, i) ∈ color x c ∪ H →
        f (corners i).1 = f (corners i).2) →
      ∀ v w, f v = f w)
    (hroot : ∀ (f : Hub → Bool) (out : Bool),
      (∀ i, (corners i).1 ≠ u → (corners i).2 ≠ u →
        Sum.inl (r, i) ∈ color x c ∪ H →
        f (corners i).1 = f (corners i).2) →
      (∀ v, v ≠ u → Sum.inr (a (r, v)).1 ∈ color x c ∪ H → f v = out) →
      ∀ v, v ≠ u → f v = out) :
    Away (graphSix a) (r, u) (color x c ∪ H) := by
  intro f hflat
  let q (b : B) := f (b, (false, 0))
  have hblock (b : B) (hbr : b ≠ r) (v w : Hub) : f (b, v) = f (b, w) := by
    apply hacross b hbr (fun z => f (b, z))
    intro i hi
    apply hflat (.inl (b, i)) hi
    · intro heq
      exact hbr (Prod.mk.inj heq).1
    · intro heq
      exact hbr (Prod.mk.inj heq).1
  have hq : ∀ b, b ≠ r → ∀ d, d ≠ r → q b = q d := by
    intro b hbr d hdr
    apply hbase q
    · intro e he h1 h2
      have he' : Sum.inr e ∈ color x c ∪ H := (mem_filter.mp he).2
      have hflat' := hflat (.inr e) he'
        (fun heq => h1 (congrArg Prod.fst heq))
        (fun heq => h2 (congrArg Prod.fst heq))
      exact (hblock (baseSix a e).1 h1 (false, 0) (a.symm (e, false)).2).trans
        (hflat'.trans
          (hblock (baseSix a e).2 h2 (false, 0) (a.symm (e, true)).2).symm)
    · exact hbr
    · exact hdr
  let e₀ : E := (a (r, u)).1
  let base : B := if (baseSix a e₀).1 = r then (baseSix a e₀).2 else (baseSix a e₀).1
  have hbase_ne : base ≠ r := by
    have hn := baseSix_loopless hd e₀
    by_cases h1 : (baseSix a e₀).1 = r
    · simp only [base, if_pos h1]
      exact fun h2 => hn (h1.trans h2.symm)
    · simp [base, h1]
  let out := q base
  have hrootBlock (v : Hub) (hv : v ≠ u) : f (r, v) = out := by
    apply hroot (fun z => f (r, z)) out
    · intro i h1 h2 hi
      apply hflat (.inl (r, i)) hi
      · exact fun heq => h1 (Prod.mk.inj heq).2
      · exact fun heq => h2 (Prod.mk.inj heq).2
    · intro v hv' he
      let e := (a (r, v)).1
      let h := (a (r, v)).2
      have htip : a.symm (e, h) = (r, v) := by
        rw [← show a (r, v) = (e, h) from rfl, a.symm_apply_apply]
      have hother : (a.symm (e, !h)).1 ≠ r := by
        have hn := baseSix_loopless hd e
        have hcur : (a.symm (e, h)).1 = r := congrArg Prod.fst htip
        cases hh : h
        · have hcur' : (a.symm (e, false)).1 = r := by simpa [hh] using hcur
          exact fun heq => hn (hcur'.trans heq.symm)
        · have hcur' : (a.symm (e, true)).1 = r := by simpa [hh] using hcur
          exact fun heq => hn (heq.trans hcur'.symm)
      have heq : f (r, v) = f (a.symm (e, !h)) := by
        cases hh : h
        · have htip' : a.symm (e, false) = (r, v) := by simpa [hh] using htip
          have hf := hflat (.inr e) he
            (by
              intro heq
              exact hv' (Prod.mk.inj (htip'.symm.trans heq)).2)
            (by
              intro heq
              change a.symm (e, true) = (r, u) at heq
              exact hother (by simpa [hh] using congrArg Prod.fst heq))
          change f (a.symm (e, false)) = f (a.symm (e, true)) at hf
          rw [htip'] at hf
          simpa [hh] using hf
        · have htip' : a.symm (e, true) = (r, v) := by simpa [hh] using htip
          have hf := hflat (.inr e) he
            (by
              intro heq
              change a.symm (e, false) = (r, u) at heq
              exact hother (by simpa [hh] using congrArg Prod.fst heq))
            (by
              intro heq
              exact hv' (Prod.mk.inj (htip'.symm.trans heq)).2)
          change f (a.symm (e, false)) = f (a.symm (e, true)) at hf
          rw [htip'] at hf
          simpa [hh] using hf.symm
      calc
        f (r, v) = f (a.symm (e, !h)) := heq
        _ = q (a.symm (e, !h)).1 :=
          (hblock _ hother _ _).symm
        _ = out := hq _ hother base hbase_ne
    · exact hv
  intro v w hv hw
  have hall (z : B × Hub) (hz : z ≠ (r, u)) : f z = out := by
    by_cases hzr : z.1 = r
    · have hzu : z.2 ≠ u := by
        intro h
        exact hz (Prod.ext hzr h)
      exact (Prod.eta z) ▸ hzr ▸ hrootBlock z.2 hzu
    · exact (hblock z.1 hzr z.2 (false, 0)).trans (hq z.1 hzr base hbase_ne)
  exact (hall v hv).trans (hall w hw).symm

#print axioms graphSix_away

end

end RailBridge.Branch
