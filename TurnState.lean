import MidpointCost
import CircleLinks

/-!
# Local turn choices

Each active fiber has two active slots. Each slot has one selected end.
This construction deletes one slot and connects its other end to the selected end of the second slot.
The lower-cost choice gives the turn bound and keeps the endpoint sum in `ZMod 2` equal to zero.
-/

namespace FundamentalMatch

open Finset

/-- Deleted slots and fiber links give a zero endpoint sum in `ZMod 2` and obey the `turnFee` bound. -/
theorem turn_state {I W F Z : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype Z]
    (v : (I × Bool × Bool) ≃ W) (pi : W → F) (T : Finset I) (ρ : Z → F)
    (hρ : Function.Injective ρ) (A B : Z → I × Bool)
    (hpi : ∀ i t, pi (v (i,t,false)) = pi (v (i,t,true)))
    (hA : ∀ z, (A z).1 ∈ T ∧ pi (v ((A z).1,(A z).2,false)) = ρ z)
    (hB : ∀ z, (B z).1 ∈ T ∧ pi (v ((B z).1,(B z).2,false)) = ρ z)
    (hr : ∀ f : I × Bool → ZMod 2, (∑ i : ↥T, (f (i.val,false) + f (i.val,true))) =
      ∑ z, (f (A z) + f (B z)))
    (q : I → Bool) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ (D : Finset (I × Bool)) (u : Z → W × W),
      (∀ x ∈ D, x.1 ∈ T) ∧
      (∀ x ∈ D, ∀ y ∈ D, pi (v (x.1,x.2,false)) = pi (v (y.1,y.2,false)) → x = y) ∧
      (∀ z, pi (u z).1 = pi (u z).2) ∧
      (∀ f : W → ZMod 2,
        (∑ x ∈ D, (f (v (x.1,x.2,false)) + f (v (x.1,x.2,true)))) +
        (∑ i : ↥T, (f (v (i.val,false,q i.val)) + f (v (i.val,true,q i.val)))) +
        (∑ z, (f (u z).1 + f (u z).2)) = 0) ∧
      (∑ z, c (u z).1 (u z).2) -
        (∑ x ∈ D, c (v (x.1,x.2,false)) (v (x.1,x.2,true))) ≤
        ∑ z, turnFee (fun x : I × Bool => fun d => v (x.1,x.2,d)) c
          (A z) (B z) (q (A z).1) (q (B z).1) := by
  let vv : I × Bool → Bool → W := fun x d => v (x.1, x.2, d)
  have hpid (x : I × Bool) (d : Bool) : pi (vv x d) = pi (vv x false) := by
    cases d
    · rfl
    · exact (hpi x.1 x.2).symm
  have hside (x : I × Bool) (d : Bool) : c (vv x d) (vv x (!d)) = c (vv x false) (vv x true) := by
    cases d
    · rfl
    · exact cs _ _
  have hflip (f : W → ZMod 2) (x : I × Bool) (d : Bool) :
      f (vv x false) + f (vv x true) = f (vv x d) + f (vv x (!d)) := by
    cases d
    · rfl
    · exact add_comm _ _
  have hz2 (x y w : ZMod 2) : (x + y) + (x + w) + (y + w) = 0 := by
    calc (x + y) + (x + w) + (y + w) = (2 : ZMod 2) * (x + y + w) := by ring
      _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hz2' (x y w : ZMod 2) : (x + y) + (w + x) + (w + y) = 0 := by
    calc (x + y) + (w + x) + (w + y) = (2 : ZMod 2) * (x + y + w) := by ring
      _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hlocal (z : Z) :
      ∃ (d : I × Bool) (p : W × W),
        d.1 ∈ T ∧
        pi (vv d false) = ρ z ∧
        pi p.1 = pi p.2 ∧
        (∀ f : W → ZMod 2,
          (f (vv d false) + f (vv d true)) +
          (f (vv (A z) (q (A z).1)) + f (vv (B z) (q (B z).1))) +
          (f p.1 + f p.2) = 0) ∧
        c p.1 p.2 - c (vv d false) (vv d true) ≤
          turnFee vv c (A z) (B z) (q (A z).1) (q (B z).1) := by
    let a := A z
    let b := B z
    let i := q a.1
    let j := q b.1
    have htriA : c (vv a (!i)) (vv b j) - c (vv a false) (vv a true) ≤ c (vv a i) (vv b j) := by
      have h := ct (vv a (!i)) (vv a i) (vv b j)
      have hs := hside a (!i)
      simp only [Bool.not_not] at hs
      linarith
    have htriB : c (vv a i) (vv b (!j)) - c (vv b false) (vv b true) ≤ c (vv a i) (vv b j) := by
      have h := ct (vv a i) (vv b j) (vv b (!j))
      have hs := hside b j
      linarith
    rcases le_total
        (c (vv a (!i)) (vv b j) - c (vv a false) (vv a true))
        (c (vv a i) (vv b (!j)) - c (vv b false) (vv b true)) with hle | hle
    · refine ⟨a, (vv a (!i), vv b j), (hA z).1, (hA z).2, ?_, ?_, ?_⟩
      · rw [hpid a (!i), hpid b j, (hA z).2, (hB z).2]
      · intro f
        rw [hflip f a i]
        exact hz2 _ _ _
      · simp only [turnFee, halfLink, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
        exact le_min htriA (le_min le_rfl hle)
    · refine ⟨b, (vv a i, vv b (!j)), (hB z).1, (hB z).2, ?_, ?_, ?_⟩
      · rw [hpid a i, hpid b (!j), (hA z).2, (hB z).2]
      · intro f
        rw [hflip f b j]
        exact hz2' _ _ _
      · simp only [turnFee, halfLink, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
        exact le_min htriB (le_min hle le_rfl)
  choose d u h1 h2 h3 h4 h5 using hlocal
  have hd_inj : Function.Injective d := by
    intro z₁ z₂ heq
    apply hρ
    rw [← h2 z₁, ← h2 z₂, heq]
  refine ⟨univ.image d, u, ?_, ?_, h3, ?_, ?_⟩
  · intro x hx
    rcases mem_image.mp hx with ⟨z, -, rfl⟩
    exact h1 z
  · intro x hx y hy heq
    rcases mem_image.mp hx with ⟨z₁, -, rfl⟩
    rcases mem_image.mp hy with ⟨z₂, -, rfl⟩
    have hz : z₁ = z₂ := by
      apply hρ
      rw [← h2 z₁, ← h2 z₂]
      exact heq
    rw [hz]
  · intro f
    rw [sum_image (fun z₁ _ z₂ _ h => hd_inj h)]
    have hT := hr (fun x => f (vv x (q x.1)))
    dsimp only [vv] at hT ⊢
    rw [hT, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_eq_zero (fun z _ => h4 z f)
  · rw [sum_image (fun z₁ _ z₂ _ h => hd_inj h), ← sum_sub_distrib]
    exact sum_le_sum (fun z _ => h5 z)

#print axioms turn_state

end FundamentalMatch
