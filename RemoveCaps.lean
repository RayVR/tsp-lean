import ThreeGlue
import TriangleCap

/-!
# Removal of two triangles

The two pieces have color distributions on their completions by a triangle.
Each pair of triangle edges has different colors with probability two thirds.
The two triangles disappear in the union.
-/

namespace RailBridge.Seam
open Finset Paired

variable {L R V E D I J : Type} [Fintype L] [Fintype R] [Fintype V]
    [Fintype E] [Fintype D] [Fintype I] [Fintype J]
    {a : E → L × L} {b : D → R × R} {u : Fin 3 → L} {v : Fin 3 → R}
    {p : I → ℝ} {q : J → ℝ} {X : I → E ⊕ Fin 3 → Bool} {Y : J → D ⊕ Fin 3 → Bool}

/-- Only the connection to the third port needs a test.
The test uses the color of the minority edge on each triangle. -/
theorem remove_triangles (l : L → V) (r : R → V) (hport : ∀ j, l (u j) = r (v j))
    (cover : ∀ w, (∃ s, l s = w) ∨ ∃ t, r t = w)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (ha : ColorRank (cap a u) p X) (hb : ColorRank (cap b v) q Y)
    (hx : ∀ i c, EvenState (cap a u) (color (X i) c))
    (hy : ∀ j c, EvenState (cap b v) (color (Y j) c))
    (hd : ∀ k : Fin 3, sep p X (.inr (k+1)) (.inr (k+2)) = 2/3)
    (he : ∀ k : Fin 3, sep q Y (.inr (k+1)) (.inr (k+2)) = 2/3)
    (s : I → Bool) (t : J → Bool)
    (hl : ∀ i, s i = true → Together a u (color (align false (X i)) false))
    (hr : ∀ j, t j = true → Together b v (color (align true (Y j)) true))
    (hone : ∀ k, (∑ i, if s i = false ∧ third (X i ∘ Sum.inr) = k then p i else 0) +
      (∑ j, if t j = false ∧ third (Y j ∘ Sum.inr) = k then q j else 0) ≤ 1/3)
    (hall : (∑ i, if s i then 0 else p i) + (∑ j, if t j then 0 else q j) ≤ 2/3) :
    ∃ (W : Type) (_ : Fintype W) (ρ : W → ℝ) (Z : W → E ⊕ D → Bool),
      (∀ w, 0 ≤ ρ w) ∧ (∑ w, ρ w = 1) ∧
      (∀ w c, EvenState (joined l r a b) (color (Z w) c)) ∧
      ColorRank (joined l r a b) ρ Z := by
  obtain ⟨hx', hm⟩ := third_uniform hp hp1 X hd
  obtain ⟨hy', hn⟩ := third_uniform hq hq1 Y he
  have hp0 := fun i => (hp i).le
  have hq0 := fun j => (hq j).le
  have hax : PortRank a u p (fun i => align false (X i)) := align_rank hp0 ha false
  have hby : PortRank b v q (fun j => align true (Y j)) := align_rank hq0 hb true
  exact three_glue (X := fun i => align false (X i)) (Y := fun j => align true (Y j))
    (a := a) (b := b) (u := u) (v := v) l r hport cover hp0 hq0 hp1 hax hby
    (fun i => third (X i ∘ Sum.inr)) (fun j => third (Y j ∘ Sum.inr))
    (fun k => (hm k).trans (hn k).symm)
    (fun i => align_odd (x := X i) (a := a) (u := u) (hx i) (hx' i) false)
    (fun j => align_odd (x := Y j) (a := b) (u := v) (hy j) (hy' j) true) s t hl hr hone hall

#print axioms remove_triangles

end RailBridge.Seam

/-!
# Rank bound across a triangle cap

A `ColorRank` bound on the triangle cap and a `PortRank` bound on the right side give `ColorRank` on `joined`.
The left side sets the minority color of the triangle to `false`.
-/

namespace RailBridge.Seam
open Finset Paired

private lemma minority_ends : ∀ (t : Fin 3 → Bool), (∃ j k : Fin 3, t j ≠ t k) →
    ∀ k : Fin 3, (t k ^^ t (third t)) = false →
    k + 1 ≠ third t ∧ k + 2 ≠ third t := by decide

variable {L R V E D I : Type} [Fintype L] [Fintype R] [Fintype V]
    [Fintype E] [Fintype D] [Fintype I]
    {a : E → L × L} {b : D → R × R} {u : Fin 3 → L} {v : Fin 3 → R}
    {p : I → ℝ} {X : I → E ⊕ Fin 3 → Bool} {Y : I → D → Bool}

/-- A `ColorRank` bound on `cap a u` and a `PortRank` bound on `b` give `ColorRank` on `joined`. -/
theorem splice_triangle (l : L → V) (r : R → V) (hport : ∀ j, l (u j) = r (v j))
    (cover : ∀ w, (∃ s, l s = w) ∨ ∃ t, r t = w)
    (hp : ∀ i, 0 ≤ p i)
    (ha : ColorRank (cap a u) p X) (hb : PortRank b v p Y)
    (hx : ∀ i c, EvenState (cap a u) (color (X i) c))
    (hd : ∀ i, ∃ j k : Fin 3, X i (.inr j) ≠ X i (.inr k))
    (hr : ∀ i, Together b v (color (Y i) true)) :
    ColorRank (joined l r a b) p (fun i => Sum.elim (align false (X i)) (Y i)) := by
  rw [ColorRank]
  refine RankBound.splice l r cover ⟨u 0, v 0, hport 0⟩
    (colorRank_flip hp ha (fun i => X i (.inr (third (X i ∘ Sum.inr))))) hb ?_ ?_
  · rintro ⟨i, c⟩ z hz (e | k) he
    · exact hz (.inl e) (by simpa [color, align] using he)
    · cases c
      · have hne := minority_ends (X i ∘ Sum.inr) (hd i) k (by simpa [color] using he)
        exact (align_odd (hx i) (hd i) false false).links (z ∘ l)
          (fun d hd => hz (.inl d) (by simpa [color] using hd)) (k + 1) (k + 2) hne.1 hne.2
      · have hlink := hr i (z ∘ r)
          (fun d hd => hz (.inr d) (by simpa [color] using hd)) (k + 1) (k + 2)
        simpa [cap, hport] using hlink
  · rintro ⟨i, c⟩ z hz hL (d | ⟨j, k⟩) he
    · exact hz (.inr d) (by simpa [color] using he)
    · simpa [hport] using hL (u j) (u k)

#print axioms colorRank_flip
#print axioms splice_triangle

end RailBridge.Seam

/-! A connection on one piece suffices for the cancellation on the other piece. -/

namespace RailBridge.Seam
open Finset Paired

variable {L R V E D I J : Type} [Fintype L] [Fintype R] [Fintype V]
    [Fintype E] [Fintype D] [Fintype I] [Fintype J]
    {a : E → L × L} {b : D → R × R} {u : Fin 3 → L} {v : Fin 3 → R}
    {p : I → ℝ} {q : J → ℝ} {X : I → E ⊕ Fin 3 → Bool} {Y : J → D ⊕ Fin 3 → Bool}

/-- One piece always connects all ports in the minority color.
The other piece has no connection test after removal of its triangle. -/
theorem one_side (l : L → V) (r : R → V) (hport : ∀ j, l (u j) = r (v j))
    (cover : ∀ w, (∃ s, l s = w) ∨ ∃ t, r t = w)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (ha : ColorRank (cap a u) p X) (hb : ColorRank (cap b v) q Y)
    (hx : ∀ i c, EvenState (cap a u) (color (X i) c))
    (hy : ∀ j c, EvenState (cap b v) (color (Y j) c))
    (hd : ∀ k : Fin 3, sep p X (.inr (k+1)) (.inr (k+2)) = 2/3)
    (he : ∀ k : Fin 3, sep q Y (.inr (k+1)) (.inr (k+2)) = 2/3)
    (hr : ∀ j, Together b v (color (align true (Y j)) true)) :
    ∃ (W : Type) (_ : Fintype W) (ρ : W → ℝ) (Z : W → E ⊕ D → Bool),
      (∀ w, 0 ≤ ρ w) ∧ (∑ w, ρ w = 1) ∧
      (∀ w c, EvenState (joined l r a b) (color (Z w) c)) ∧
      ColorRank (joined l r a b) ρ Z := by
  obtain ⟨hx', hm⟩ := third_uniform hp hp1 X hd
  obtain ⟨hy', hn⟩ := third_uniform hq hq1 Y he
  obtain ⟨W, _, ρ, i, j, hρ, hmatch, hi, hj⟩ :=
    same_mark p q (fun i => (hp i).le) (fun j => (hq j).le)
      (fun i => third (X i ∘ Sum.inr)) (fun j => third (Y j ∘ Sum.inr))
      (fun k => (hm k).trans (hn k).symm)
  refine ⟨W, inferInstance, ρ, fun w =>
    Sum.elim (align false (X (i w))) (align true (Y (j w))), hρ, ?_, ?_, ?_⟩
  · simpa [hp1] using hi (fun _ => 1)
  · intro w c
    refine join_even l r hport (align_odd (hx (i w)) (hx' (i w)) false c) ?_
    rw [hmatch]
    exact align_odd (hy (j w)) (hy' (j w)) true c
  · have hby : PortRank b v q (fun j => align true (Y j)) := align_rank (fun j => (hq j).le) hb true
    unfold ColorRank at ha
    unfold PortRank at hby
    intro α _ H f hc hf
    exact splice_triangle (a := a) (b := b) (u := u) (v := v)
      (X := X ∘ i) (Y := fun w => align true (Y (j w))) l r hport cover hρ
      (ha.samples hρ i hi) (hby.samples hρ j hj) (fun w => hx (i w))
      (fun w => hx' (i w)) (fun w => hr (j w)) H f hc hf

#print axioms one_side

end RailBridge.Seam
