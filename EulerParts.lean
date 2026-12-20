import EulerColumns

namespace RailBridge.Chords
open Finset
variable {V : Type}
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}
    {D : Finset V}

/-- These equations use all the rows. For a vertex not in `D`,
an even row sum can give one more constraint on `D`. -/
def Determined (U : V → V × Bool → ZMod 2) (D : Finset V) : Prop :=
  ∀ f : V → ZMod 2, (∀ v, (∑ u ∈ D, entry U v u * (f u - f v)) = 0) →
    ∀ v ∈ D, ∀ u ∈ D, f v = f u

theorem Rigid.determined (h : Rigid U D) : Determined U D :=
  fun f hf => h f fun v _ => hf v

theorem code_diff (U : V → V × Bool → ZMod 2) (D : Finset V) (v : V) :
    code U D (v,false) - code U D (v,true) = ∑ u ∈ D, entry U v u := by
  simp only [code, entry, sum_sub_distrib]

variable [DecidableEq V]

private theorem sum_step (hU : Columns R U) (D : Finset V) (g : V → ZMod 2) (p : V × Bool) :
    (∑ u ∈ D, U u (R p) * g u) - (∑ u ∈ D, U u p * g u) =
      if p.1 ∈ D then g p.1 else 0 := by
  simp only [← sum_sub_distrib, ← sub_mul, hU _ p, ite_mul, one_mul, zero_mul, sum_ite_eq]

theorem Single.equations (hr : Single R) (hU : Columns R U)
    {f : V → ZMod 2} {y : V × Bool → ZMod 2}
    (hy : ∀ p, y (R p) - y p = if p.1 ∈ D then f p.1 else 0)
    (hv : ∀ v, y (v,false) - y (v,true) =
      (code U D (v,false) - code U D (v,true)) * f v) :
    ∀ v, (∑ u ∈ D, entry U v u * (f u - f v)) = 0 := by
  let z (p : V × Bool) := ∑ u ∈ D, U u p * f u
  have hz (p) : z (R p) - z p = if p.1 ∈ D then f p.1 else 0 := sum_step hU D f p
  intro v
  have he := hr.constant (fun p => y p - z p) (by
    intro p
    change (y (R p) - z (R p)) - (y p - z p) = 0
    rw [sub_sub_sub_comm, hy, hz, sub_self]) (v,false) (v,true)
  have h : z (v,false) - z (v,true) = (∑ u ∈ D, entry U v u) * f v := by
    rw [← code_diff, ← hv]
    have e := sub_eq_zero.mpr he
    rw [sub_sub_sub_comm, sub_eq_zero] at e
    exact e.symm
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  simpa only [z, ← sum_sub_distrib, ← sub_mul, entry] using sub_eq_zero.mpr h

end RailBridge.Chords

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}

    {D : Finset V}

def side (U : V → V × Bool → ZMod 2) (D : Finset V) (b : ZMod 2) : Finset V :=
  reach U D ∪ univ.filter fun v => code U D (v,false) = b

private theorem miss (a b : ZMod 2) : a ≠ b → 1 + a - b = 0 := by
  revert a b
  decide

private theorem other (a b c : ZMod 2) : a ≠ b → a ≠ c → b = c := by
  revert a b c
  decide

theorem Determined.connected (hd : Determined U D) (hne : D.Nonempty)
    (hr : Single R) (hU : Columns R U) (b : ZMod 2) :
    ConnectedExcept (edge R) (part R (code U D) b) (side U D b)ᶜ := by
  intro z hz
  obtain ⟨r, hD⟩ := hne
  let f (v : V) : ZMod 2 := if z v = z r then 0 else 1
  let y (p : V × Bool) := (1 + code U D p - b) * f p.1
  have step (p) : y (R p) - y p = if p.1 ∈ D then f p.1 else 0 := by
    have ha : y (R p) = (1 + code U D (R p) - b) * f p.1 := by
      by_cases h : code U D (R p) = b
      · have e : z p.1 = z (R p).1 := hz p (by simp [part, h])
        simp only [y, f, e]
      · simp only [y, miss _ _ h, zero_mul]
    rw [ha]
    unfold y
    rw [← sub_mul, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, code_step hU D p]
    simp
  have eqs := hr.equations hU step (fun v => by
    simp only [y, ← sub_mul, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub])
  have hzero (v) (hv : v ∈ D) : f v = 0 := by
    rw [hd f eqs v hv r hD]
    simp [f]
  have hy (p) : y p = 0 := by
    rw [hr.constant y (fun a => by
      rw [step]
      split
      · exact hzero _ ‹_›
      · rfl) p (r,false)]
    simp [y, hzero r hD]
  have ha (v) (hv : v ∉ (side U D b)ᶜ) : z v = z r := by
    have hv' : v ∈ side U D b := by simpa using hv
    have hand (i : Bool) (h : code U D (v,i) = b) : f v = 0 := by
      simpa [y, h] using hy (v,i)
    suffices f v = 0 by simpa [f] using this
    rcases mem_union.mp hv' with hrch | he
    · rcases mem_union.mp hrch with hin | he
      · exact hzero _ hin
      have h := (mem_filter.mp he).2
      rw [← code_diff, sub_ne_zero] at h
      by_cases hf : code U D (v,false) = b
      · exact hand false hf
      · exact hand true (other _ _ _ h hf)
    · exact hand false (mem_filter.mp he).2
  exact fun v hv u hu => (ha v hv).trans (ha u hu).symm

end RailBridge.Chords

/-!
# Connected parts and vertex values

If each color part is connected on the side set, each solution of the
chord equations is constant on `D`.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}

theorem determined_of_connected {D : Finset V} (hU : Columns R U)
    (hc : ∀ b, ConnectedExcept (edge R) (part R (code U D) b) (side U D b)ᶜ) :
    Determined U D := by
  intro f hf
  let y (p : V × Bool) : ZMod 2 := ∑ u ∈ D, U u p * f u
  let x (p : V × Bool) : ZMod 2 := code U D p
  let H (b : ZMod 2) (p : V × Bool) : ZMod 2 := y p - (x p - b) * f p.1
  have hpair (b : ZMod 2) (v : V) : H b (v, false) = H b (v, true) := by
    apply sub_eq_zero.mp
    have hd : y (v, false) - y (v, true) - (x (v, false) - x (v, true)) * f v = 0 := by
      rw [code_diff, sum_mul]
      simpa only [y, ← sum_sub_distrib, ← sub_mul, ← mul_sub, entry] using hf v
    calc
      H b (v, false) - H b (v, true)
          = y (v, false) - y (v, true) - (x (v, false) - x (v, true)) * f v := by
            simp only [H]; ring
      _ = 0 := hd
  let L (b : ZMod 2) (v : V) : ZMod 2 := H b (v, false)
  have hL (b : ZMod 2) (p : V × Bool) : H b p = L b p.1 := by
    rcases p with ⟨v, _ | _⟩
    · rfl
    · exact (hpair b v).symm
  have hedge (b : ZMod 2) (p : V × Bool) (hp : p ∈ part R (code U D) b) :
      L b p.1 = L b (R p).1 := by
    have hxb : x (R p) = b := (mem_filter.mp hp).2
    have hxy : y (R p) - y p = (x (R p) - x p) * f p.1 := by
      rw [sum_step hU D f p, code_step hU D p]
      split_ifs <;> simp
    rw [← hL, ← hL]
    apply sub_eq_zero.mp
    calc
      H b p - H b (R p)
          = (x (R p) - b) * f (R p).1 - (y (R p) - y p - (x (R p) - x p) * f p.1) -
            (x (R p) - b) * f p.1 := by
            simp only [H]; ring
      _ = 0 := by rw [hxy, hxb]; ring
  have hconst (b : ZMod 2) {v u : V} (hv : v ∈ D) (hu : u ∈ D) : L b v = L b u := by
    have h := hc b (fun w => decide (L b w = L b u))
      (fun p hp => by simp only [edge, hedge b p hp])
      v (by simp [side, reach, hv]) u (by simp [side, reach, hu])
    simpa using h
  intro v hv u hu
  have hdiff (w : V) : L 1 w - L 0 w = f w := by
    simp only [L, H]; ring
  rw [← hdiff v, ← hdiff u, hconst 1 hv hu, hconst 0 hv hu]

#print axioms determined_of_connected

end RailBridge.Chords
