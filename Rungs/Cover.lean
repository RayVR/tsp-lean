import Rungs.Peel

/-!
# The cost of connectivity from a cover of two-edge cuts
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {p : ℝ}

/-- Each shore of a two-edge cut must receive mass at least p. -/
def Cover (g : E → V × V) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1/3 ∧ ∃ y : V → ℝ, (∀ x, 0 ≤ y x) ∧ (∑ x, y x) ≤ 1 ∧
    ∀ U : Finset V, boundary g (fun x => decide (x ∈ U)) = 2 → p ≤ ∑ x ∈ U, y x

omit [DecidableEq E] in
theorem Core.uniform_cover (hg : Core g) (hp : 0 ≤ p) (hp' : p ≤ 1/3)
    (hn : p * Fintype.card V ≤ 4) : Cover g p := by
  refine ⟨hp,hp',fun _ => p/4,fun _ => by positivity,?_,?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul]
    linarith
  intro U hu
  have h := hg.cut_count U
  have hn₂ : U.card ≠ 2 := by
    intro he
    have := hg.pair U he
    omega
  have hl : (4:ℝ) ≤ U.card := by exact_mod_cast (show 4 ≤ U.card by omega)
  rw [sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right hl hp]

omit [DecidableEq E] in
theorem cover_of_three
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f) (hp : 0 ≤ p) (hp' : p ≤ 1/3) :
    Cover g p := by
  refine ⟨hp,hp',fun _ => 0,fun _ => le_rfl,by simp,?_⟩
  intro U hu
  have hn : PathSubtour.Nonconstant (fun x => decide (x ∈ U)) := by
    by_contra hn
    have he (x y : V) : decide (x ∈ U) = decide (y ∈ U) :=
      Classical.byContradiction fun h => hn ⟨x,y,h⟩
    have hz (e : E) : jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U)) = 0 :=
      if_pos (he _ _)
    simp [boundary,hz] at hu
  have := hc _ hn
  omega

omit [DecidableEq E] in
theorem class_bound (hg : Core g) (hp : p ≤ 1/3) {y : V → ℝ}
    (hy : ∀ x, 0 ≤ y x) (hu : ∀ U : Finset V,
      boundary g (fun x => decide (x ∈ U)) = 2 → p ≤ ∑ x ∈ U, y x)
    (f : V → V) (q : V) (i j : V) (hi : f i = q) (hj : f j ≠ q) :
    2 ≤ (∑ e, if decide (f (g e).1 = q) ≠ decide (f (g e).2 = q) then 1 - p else 0) +
      2 * ∑ x ∈ univ.filter (fun x => f x = q), y x := by
  let h (x : V) := decide (f x = q)
  have hc := hg.cuts h ⟨i,j,by simp [h,hi,hj]⟩
  have he : (∑ e, if decide (f (g e).1 = q) ≠ decide (f (g e).2 = q) then 1-p else 0) =
      (boundary g h : ℝ) * (1-p) := by
    unfold boundary
    rw [Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro e _
    simp [jump,h,ite_mul]
  rw [he]
  rcases eq_or_lt_of_le hc with hc|hc
  · have hc' := hu (univ.filter (fun x => f x = q)) (by simpa [h] using hc.symm)
    rw [← hc,Nat.cast_ofNat]
    linarith
  have hs : (3 : ℝ) ≤ boundary g h := by exact_mod_cast (show 3 ≤ boundary g h by omega)
  have hn := sum_nonneg (s := univ.filter (fun x => f x = q)) fun x _ => hy x
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ 1-p by linarith)]

theorem cover_connection (hg : Core g) [Nonempty V] (h : Cover g p) (S : Finset E)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ T : Finset E, Connected g (S ∪ T) ∧ (∑ e ∈ T, w e) ≤ (1-p) * ∑ e, w e := by
  obtain ⟨_,hp,y,hy,ht,hu⟩ := h
  have hn : 0 ≤ 1-p := by linarith
  have hpart : PartitionBounds (fun _ : Unit => g) (fun _ => S) (fun _ => 1) (fun _ => 1-p) := by
    intro P F hF
    rw [Fintype.sum_unique,one_mul]
    let f := F ()
    let Q := univ.image f
    change ((Q.card - 1 : ℕ) : ℝ) ≤ _
    by_cases hQ : 1 < Q.card
    · have hclass (q) (hq : q ∈ Q) :
          2 ≤ (∑ e, if decide (f (g e).1 = q) ≠ decide (f (g e).2 = q) then 1-p else 0) +
            2 * ∑ x ∈ univ.filter (fun x => f x = q), y x := by
        obtain ⟨i,_,hi⟩ := mem_image.mp hq
        have ho : ∃ j, f j ≠ q := by
          by_contra! hx
          have he : Q ⊆ {q} := image_subset_iff.mpr (by simp [hx])
          have := card_le_card he
          simp at this
          omega
        obtain ⟨j,hj⟩ := ho
        exact class_bound hg hp hy hu f q i j hi hj
      have hsum := sum_le_sum hclass
      have hf : ∑ q ∈ Q, ∑ x ∈ univ.filter (fun x => f x = q), y x = ∑ x, y x :=
        sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _
      rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,hf,
        sum_fiber_cuts_weighted g (fun _ => 1-p) f,← sum_filter] at hsum
      have ha : (univ.filter fun e => f (g e).1 ≠ f (g e).2) ⊆ P := by
        intro e he
        exact Classical.byContradiction fun h => (mem_filter.mp he).2 (hF () e (Or.inr h))
      have hb := sum_le_sum_of_subset_of_nonneg (f := fun _ => 1-p) ha (fun _ _ _ => hn)
      rw [Nat.cast_sub (by omega : 1 ≤ Q.card),Nat.cast_one]
      linarith
    rw [show Q.card - 1 = 0 by omega,Nat.cast_zero]
    exact sum_nonneg fun _ _ => hn
  obtain ⟨F,hc,hF⟩ := joint_fee (fun _ => hg.connected) (fun _ => zero_le_one) hpart w hw
  exact ⟨F (),hc (),by simpa [mul_sum] using hF⟩

#print axioms Core.uniform_cover
#print axioms cover_connection

end
end RailBridge.Rungs
