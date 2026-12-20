import PortCuts

/-!
# Splice across a two-edge cut

A splice replaces the two edges of a two-edge cut with one edge on the `true` side.
The new graph on that side satisfies the `Frame` conditions.
A map that is equal across unmarked edges of `A` is also equal across unmarked edges after the
splice.
-/

namespace RailBridge.Ports

open Finset

variable {P J : Type} [DecidableEq P]
  {A : Finset P} {v t : P → P} {M : J → Finset P} {r x y : P}

@[simp] theorem splice_left (t : P → P) (x y : P) : splice t x y x = y := by
  simp [splice]

@[simp] theorem splice_right (t : P → P) (x y : P) : splice t x y y = x := by
  by_cases h : y = x <;> simp [splice, h]

theorem splice_other (t : P → P) {x y p : P} (hx : p ≠ x) (hy : p ≠ y) :
    splice t x y p = t p := by
  simp [splice, hx, hy]

private theorem mem_out_left {f : P → Bool} (ho : out A v t f = {x, y}) :
    x ∈ A ∧ f (v x) = true ∧ f (v (t x)) = false := by
  have hx : x ∈ out A v t f := ho ▸ mem_insert_self x {y}
  simpa [out] using hx

private theorem mem_out_right {f : P → Bool} (ho : out A v t f = {x, y}) :
    y ∈ A ∧ f (v y) = true ∧ f (v (t y)) = false := by
  have hy : y ∈ out A v t f := ho ▸ mem_insert_of_mem (mem_singleton_self y)
  simpa [out] using hy

/-- The map `t` sends the outgoing ports of `f` to those of the opposite shore. -/
theorem Frame.out_not (h : Frame A v t M) (f : P → Bool) :
    out A v t (fun u => !f u) = (out A v t f).image t := by
  ext p
  simp only [out, mem_filter, mem_image, Bool.not_eq_true', Bool.not_eq_false']
  constructor
  · rintro ⟨hp, hf0, hf1⟩
    exact ⟨t p, ⟨h.closed p hp, hf1, by rwa [h.inv p hp]⟩, h.inv p hp⟩
  · rintro ⟨q, ⟨hq, hq1, hq0⟩, rfl⟩
    exact ⟨h.closed q hq, hq0, by rwa [h.inv q hq]⟩

/-- For a two-edge cut, `x` is in `M j` if and only if `y` is in `M j`. -/
theorem Frame.pair_mark (h : Frame A v t M) (f : P → Bool)
    (ho : out A v t f = {x, y}) (j : J) :
    x ∈ M j ↔ y ∈ M j := by
  have hf := h.free j f
  rw [ho] at hf
  constructor <;> intro hm <;> by_contra hnm <;> apply hf
  · have hs : ({x, y} : Finset P) \ M j = {y} := by
      ext p
      simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨hp, hnp⟩ => hp.resolve_left (fun hpx => hnp (hpx ▸ hm)),
        fun hpy => ⟨Or.inr hpy, hpy ▸ hnm⟩⟩
    rw [hs, card_singleton]
  · have hs : ({x, y} : Finset P) \ M j = {x} := by
      ext p
      simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨hp, hnp⟩ => hp.resolve_right (fun hpy => hnp (hpy ▸ hm)),
        fun hpx => ⟨Or.inl hpx, hpx ▸ hnm⟩⟩
    rw [hs, card_singleton]

/-- An extension of `g` to the `false` side gives the same set `out` in `A` as `g` gives on the
spliced side. -/
theorem Frame.out_splice (h : Frame A v t M) (f g : P → Bool)
    (ho : out A v t f = {x, y}) :
    out (A.filter (fun p => f (v p) = true)) v (splice t x y) g =
      out A v t (fun u => if f u = true then g u else g (v x) && g (v y)) := by
  let g' : P → Bool := fun u => if f u = true then g u else g (v x) && g (v y)
  ext p
  simp only [out, mem_filter]
  by_cases hpA : p ∈ A
  · simp only [hpA, true_and]
    cases hfp : f (v p) <;> cases hftp : f (v (t p))
    · simp [g', hfp, hftp]
    · have htp : t p ∈ out A v t f := by
        simp [out, h.closed p hpA, hftp, h.inv p hpA, hfp]
      rw [ho, mem_insert, mem_singleton] at htp
      simp only [false_and, false_iff, g', hfp, hftp, ↓reduceIte, Bool.false_eq_true, not_and]
      intro hb
      rcases Bool.and_eq_true_iff.mp hb with ⟨hgx, hgy⟩
      rcases htp with htx | hty
      · simp [htx, hgx]
      · simp [hty, hgy]
    · have hp : p ∈ out A v t f := by simp [out, hpA, hfp, hftp]
      rw [ho, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp only [g', hfp, hftp, ↓reduceIte, Bool.false_eq_true, splice_left, true_and]
        cases g (v p) <;> cases g (v y) <;> simp
      · simp only [g', hfp, hftp, ↓reduceIte, Bool.false_eq_true, splice_right, true_and]
        cases g (v x) <;> cases g (v p) <;> simp
    · have hpx : p ≠ x := by
        rintro rfl
        have := (mem_out_left ho).2.2
        simp_all
      have hpy : p ≠ y := by
        rintro rfl
        have := (mem_out_right ho).2.2
        simp_all
      simp [g', hfp, hftp, splice_other t hpx hpy]
  · simp [hpA]

/-- The `true` side of a two-edge cut with `splice t x y` is a `Frame`. -/
theorem Frame.splice_side (h : Frame A v t M) (f : P → Bool)
    (ho : out A v t f = {x,y}) (hne : x ≠ y) :
    Frame (A.filter (fun p => f (v p) = true)) v (splice t x y) M := by
  have hx := mem_out_left ho
  have hy := mem_out_right ho
  have hmem : ∀ p ∈ A, f (v p) = true → p ≠ x → p ≠ y → f (v (t p)) = true := by
    intro p hpA hfp hpx hpy
    cases hftp : f (v (t p))
    · have hp : p ∈ out A v t f := by simp [out, hpA, hfp, hftp]
      rw [ho, mem_insert, mem_singleton] at hp
      exact (hp.elim hpx hpy).elim
    · rfl
  have hne_t : ∀ p ∈ A, f (v p) = true → t p ≠ x ∧ t p ≠ y := by
    intro p hpA hfp
    refine ⟨?_, ?_⟩
    · intro htx
      have h1 : p = t x := by rw [← h.inv p hpA, htx]
      rw [h1, hx.2.2] at hfp
      cases hfp
    · intro hty
      have h1 : p = t y := by rw [← h.inv p hpA, hty]
      rw [h1, hy.2.2] at hfp
      cases hfp
  refine
    { closed := fun p hp => ?_
      inv := fun p hp => ?_
      flip := fun j p hp => ?_
      touch := fun p hp => h.touch p (mem_filter.mp hp).1
      unique := fun j p hp q hq => h.unique j p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
      wide := fun g hg => ?_
      free := fun j g => ?_
      triple := fun j g hsub => ?_ }
  · rcases mem_filter.mp hp with ⟨hpA, hfp⟩
    by_cases hpx : p = x
    · subst hpx; simp [hy.1, hy.2.1]
    · by_cases hpy : p = y
      · subst hpy; simp [hx.1, hx.2.1]
      · rw [splice_other t hpx hpy]
        exact mem_filter.mpr ⟨h.closed p hpA, hmem p hpA hfp hpx hpy⟩
  · rcases mem_filter.mp hp with ⟨hpA, hfp⟩
    by_cases hpx : p = x
    · subst hpx
      simp [splice, hne.symm]
    · by_cases hpy : p = y
      · subst hpy; simp
      · obtain ⟨htx, hty⟩ := hne_t p hpA hfp
        rw [splice_other t hpx hpy, splice_other t htx hty, h.inv p hpA]
  · rcases mem_filter.mp hp with ⟨hpA, hfp⟩
    by_cases hpx : p = x
    · subst hpx; simpa using h.pair_mark f ho j
    · by_cases hpy : p = y
      · subst hpy; simpa using (h.pair_mark f ho j).symm
      · rw [splice_other t hpx hpy]
        exact h.flip j p hpA
  · rw [h.out_splice f g ho]
    apply h.wide
    rcases hg with ⟨p, hp, q, hq, hpq⟩
    rcases mem_filter.mp hp with ⟨hpA, hfp⟩
    rcases mem_filter.mp hq with ⟨hqA, hfq⟩
    exact ⟨p, hpA, q, hqA, by simpa [hfp, hfq] using hpq⟩
  · rw [h.out_splice f g ho]
    exact h.free j _
  · rw [h.out_splice f g ho] at hsub ⊢
    exact h.triple j _ hsub

/-- If `x` is not in `M j`, then `z (v x)` is equal to `z (v y)`. -/
theorem Frame.free_pair (h : Frame A v t M) (f : P → Bool)
    (ho : out A v t f = {x, y}) (j : J) (z : P → P)
    (hz : ∀ p ∈ A, p ∉ M j → z (v p) = z (v (t p)))
    (hx : x ∉ M j) :
    z (v x) = z (v y) := by
  by_contra hxy
  let g : P → Bool := fun u => f u && decide (z u = z (v x))
  have hs : out A v t g \ M j = {x} := by
    have hxl := mem_out_left ho
    ext p
    simp only [mem_sdiff, out, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hpA, hgp, hgtp⟩, hpM⟩
      simp only [g, Bool.and_eq_true, decide_eq_true_eq] at hgp
      have hzpt : z (v p) = z (v (t p)) := hz p hpA hpM
      have hzt : z (v (t p)) = z (v x) := hzpt.symm.trans hgp.2
      have hftp : f (v (t p)) = false := by
        simpa [g, hzt] using hgtp
      have hpout : p ∈ out A v t f := by simp [out, hpA, hgp.1, hftp]
      rw [ho, mem_insert, mem_singleton] at hpout
      rcases hpout with rfl | rfl
      · rfl
      · exact (hxy hgp.2.symm).elim
    · rintro rfl
      exact ⟨⟨hxl.1, by simp [g, hxl.2.1], by simp [g, hxl.2.2]⟩, hx⟩
  have hf := h.free j g
  rw [hs, card_singleton] at hf
  exact hf rfl

/-- A map `z` that is equal across unmarked edges of `A` is equal across unmarked edges of the
spliced side. -/
theorem Frame.free_splice (h : Frame A v t M) (f : P → Bool)
    (ho : out A v t f = {x,y}) (hne : x ≠ y) (j : J) (z : P → P)
    (hz : ∀ p ∈ A, p ∉ M j → z (v p) = z (v (t p))) :
    ∀ p ∈ A.filter (fun p => f (v p) = true), p ∉ M j →
      z (v p) = z (v (splice t x y p)) := by
  intro p hp hpM
  have hpA : p ∈ A := (mem_filter.mp hp).1
  by_cases hpx : p = x
  · subst hpx
    rw [splice_left]
    exact h.free_pair f ho j z hz hpM
  · by_cases hpy : p = y
    · subst hpy
      have hxM : x ∉ M j := fun hx => hpM ((h.pair_mark f ho j).mp hx)
      rw [splice, if_neg hne.symm, if_pos rfl]
      exact (h.free_pair f ho j z hz hxM).symm
    · rw [splice_other t hpx hpy]
      exact hz p hpA hpM

#print axioms Frame.pair_mark
#print axioms Frame.out_not
#print axioms Frame.out_splice
#print axioms Frame.free_pair
#print axioms Frame.splice_side
#print axioms Frame.free_splice

end RailBridge.Ports
