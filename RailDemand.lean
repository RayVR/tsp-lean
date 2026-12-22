import RankRails

/-!
# The cost of equal colors at a pair of ports

Put the two ends and all other paths in one part. Keep each internal vertex
of the selected path in its own part. If the colors agree at the port,
each step can merge parts for only one color.
-/

namespace RailBridge.Subdivision
open Finset Paired
noncomputable section

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {n : ℕ} {R : Equiv.Perm (I × Bool)}
    {p : Ω → ℝ} {x : Ω → (I × Bool) ⊕ (I × Fin n × Bool) → Bool}

omit [Fintype Ω] in
private theorem path_labels (hn : 2 ≤ n) (i : I)
    (hx : ∀ w, Parity (doubleRail R n) (x w)) :
    ∃ h : City I n → Fin n, Function.Surjective h ∧
    ∃ f : Ω × Bool → Fin n → Fin n,
      (∀ a e, e ∈ color (x a.1) a.2 ∨ (∀ k b, e ≠ .inr (i,k,b)) →
        f a (h (doubleRail R n e).1) = f a (h (doubleRail R n e).2)) ∧
      ∀ w, x w (.inl (i,false)) = x w (.inl (R.symm (i,false))) →
        n-2 ≤ ∑ b, ((univ.image (f (w,b))).card - 1) := by
  letI : NeZero n := ⟨by omega⟩
  let h (v : City I n) : Fin n :=
    if t : v.1 = i ∧ v.2.val < n then ⟨v.2.val,t.2⟩ else 0
  have ht (a : I × Bool) : h (tip n a) = 0 := by
    rcases a with ⟨j,b⟩
    cases b <;> apply Fin.ext <;> simp [h,tip]
  let S (a : Ω × Bool) : Finset (Fin n) :=
    univ.filter fun k => ∃ b, x a.1 (.inr (i,k,b)) = a.2
  choose f hf hc using fun a => finite_label_merge (S a) (fun k => h (i,k.castSucc))
    (fun k => h (i,k.succ))
  refine ⟨h, fun k => ⟨(i,k.castSucc), ?_⟩, f, ?_, ?_⟩
  · apply Fin.ext
    simp [h]
  · rintro a (e|⟨j,k,b⟩) he
    · simp [doubleRail,ht]
    by_cases hj : j = i
    · subst j
      have hmem := he.resolve_right (fun hh => hh k b rfl)
      exact hf a k (mem_filter.mpr ⟨mem_univ _,b,(mem_filter.mp hmem).2⟩)
    simp [doubleRail,h,hj]
  intro w hw
  have hsum : (S (w,true)).card + (S (w,false)).card = n := by
    have hsame (k : Fin n) (b : Bool) : x w (.inr (i,k,b)) = x w (.inr (i,k,false)) := by
      cases b
      · rfl
      exact ((step_colors (hx w) i k).mpr hw).symm
    simp only [S,hsame,exists_const]
    rw [card_filter,card_filter,← sum_add_distrib]
    trans ∑ _k : Fin n, 1
    · refine sum_congr rfl fun k _ => ?_
      cases x w (.inr (i,k,false)) <;> simp
    simp
  have h₁ := hc (w,true)
  have h₂ := hc (w,false)
  rw [Fintype.card_fin] at h₁ h₂
  rw [Fintype.sum_bool]
  omega

omit [Fintype I] [DecidableEq I] in
private theorem agreement_sum (hn : 2 ≤ n) (hp : ∀ i, 0 ≤ p i)
    (i : I) (f : Ω × Bool → Fin n → Fin n)
    (hf : ∀ w, x w (.inl (i,false)) = x w (.inl (R.symm (i,false))) →
      n-2 ≤ ∑ b, ((univ.image (f (w,b))).card - 1)) :
    ((n:ℝ) - 2) * (∑ w, if x w (.inl (i,false)) = x w (.inl (R.symm (i,false)))
      then p w else 0) ≤
    ∑ a, p a.1 * (((univ.image (f a)).card - 1 : ℕ) : ℝ) := by
  rw [mul_sum,Fintype.sum_prod_type]
  refine sum_le_sum fun w _ => ?_
  dsimp only
  rw [← mul_sum]
  split
  next he =>
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hp w)
    have hh := Nat.cast_le (α := ℝ) |>.mpr (hf w he)
    rw [Nat.cast_sum] at hh
    simpa [Nat.cast_sub hn] using hh
  simp only [mul_zero]
  exact mul_nonneg (hp _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- For a row with agreement, the path partition needs `n − 2` or more connections.
The rank bound permits `(n − 1)/3` on average. -/
theorem rank_agreement (hn : 2 ≤ n) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ w, Parity (doubleRail R n) (x w))
    (hr : ColorRank (doubleRail R n) p x) (i : I) :
    ((n:ℝ) - 2) * (∑ w, if x w (.inl (i,false)) = x w (.inl (R.symm (i,false)))
      then p w else 0) ≤ (n-1)/3 := by
  obtain ⟨h,honto,f,hf,hcount⟩ := path_labels hn i hx
  have hR := hr h (fun a => f a ∘ h) (fun a e he => hf a e (Or.inl he))
    (fun a u v he => congrArg (f a) he)
  simp only [← image_image,image_univ_of_surjective honto,card_univ,Fintype.card_fin] at hR
  refine (agreement_sum hn hp i f hcount).trans (hR.trans_eq ?_)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  ring

/-- At repair allowance `b` on each edge, the same path has budget `2nb`. -/
theorem price_agreement (hn : 2 ≤ n) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ w, Parity (doubleRail R n) (x w)) {b : ℝ}
    (hr : PartitionBounds (fun _ => doubleRail R n)
      (fun a : Ω × Bool => color (x a.1) a.2) (fun a => p a.1) (fun _ => b)) (i : I) :
    ((n:ℝ) - 2) * (∑ w, if x w (.inl (i,false)) = x w (.inl (R.symm (i,false)))
      then p w else 0) ≤ 2*n*b := by
  obtain ⟨h,honto,f,hf,hcount⟩ := path_labels hn i hx
  let onPath (a : Fin n × Bool) : (I × Bool) ⊕ (I × Fin n × Bool) := .inr (i,a)
  have hinj : Function.Injective onPath := fun u v huv =>
    Prod.mk_right_injective i (Sum.inr.inj huv)
  obtain ⟨σ,hσ⟩ := honto.hasRightInverse
  have hi := hσ.injective
  have hR := hr (univ.image onPath) (fun a => σ ∘ f a ∘ h) (by
    intro a e he
    apply congrArg σ
    apply hf a e
    rcases he with he|he
    · exact Or.inl he
    exact Or.inr fun k c hk => he (mem_image.mpr ⟨(k,c),mem_univ _,hk.symm⟩))
  simp only [← image_image,image_univ_of_surjective honto,card_image_of_injective _ hi,
    sum_image hinj.injOn,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul] at hR
  refine (agreement_sum hn hp i f hcount).trans (hR.trans_eq ?_)
  push_cast
  ring

#print axioms rank_agreement
#print axioms price_agreement
end
end RailBridge.Subdivision
