import ManyPairs.RateCuts

/-!
# Parity inequalities at one vertex
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Odd subsets of a star give the parity conditions on its edge counts. -/
def LocalParity (k : ℕ) (p : E → ℕ) (B : Finset E) : Prop :=
  ∀ d : E → Bool, Odd (∑ e ∈ B, (d e).toNat) →
    k ≤ ∑ e ∈ B, if d e then k - p e else p e

/-- The rates on a pair and its connector must form a triangle of perimeter at most two. -/
def PairTriangle (k : ℕ) (p : E → ℕ) (B : Finset E) (z : ℕ) : Prop :=
  z ≤ (∑ e ∈ B, p e) ∧
  (∑ e ∈ B, p e) + z ≤ 2*k ∧
  ∀ e ∈ B, 2*p e ≤ (∑ a ∈ B, p a) + z

variable {k z : ℕ} {p : E → ℕ} {B : Finset E}

omit [Fintype E] in
theorem PairTriangle.flip (hp : PairTriangle k p B z) (hc : B.card = 2)
    (d : E → Bool) (t : Bool) (hd : Odd ((∑ e ∈ B, (d e).toNat) + t.toNat)) :
    k ≤ (∑ e ∈ B, if d e then k - p e else p e) + (if t then k-z else z) := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hx := h₃ x (by simp)
  have hy := h₃ y (by simp)
  cases hdx : d x <;> cases hdy : d y <;> cases t <;>
    simp [hxy,hdx,hdy,Odd] at h₁ h₂ hx hy hd ⊢ <;> omega

#print axioms PairTriangle.flip

omit [Fintype E] in
theorem PairTriangle.join {C : Finset E} (hp : PairTriangle k p B z)
    (hq : PairTriangle k p (C \ B) z)
    (hb : B ⊆ C) (hc : B.card = 2) (hd : C.card = 4) (hz : z ≤ k) :
    LocalParity k p C := by
  have hcd : (C \ B).card = 2 := by rw [card_sdiff hb,hd,hc]
  intro d h
  rw [← sum_sdiff hb] at h ⊢
  by_cases hodd : Odd (∑ e ∈ B, (d e).toNat)
  · have hu := hp.flip hc d false (by simpa)
    have hv := hq.flip hcd d true (by
      simp only [Nat.odd_iff,Bool.toNat_true] at h hodd ⊢
      omega)
    simp only [Bool.false_eq_true,↓reduceIte] at hu hv
    omega
  · have hu := hp.flip hc d true (by
      simp only [Nat.odd_iff,Bool.toNat_true] at h hodd ⊢
      omega)
    have hv := hq.flip hcd d false (by
      simp only [Nat.odd_iff,Bool.toNat_false] at h hodd ⊢
      omega)
    simp only [Bool.false_eq_true,↓reduceIte] at hu hv
    omega

variable {J : Type} [DecidableEq J]

omit [Fintype E] in
theorem PairTriangle.half (hp : PairTriangle k p B z) (hc : B.card = 2)
    (c : J → ℕ) (j : J) (hz : c j = z) :
    LocalParity k (Sum.elim p c) (insert (.inr j) (B.image Sum.inl)) := by
  intro d h
  have hin : Sum.inr j ∉ B.image (Sum.inl : E → E ⊕ J) := by simp
  rw [sum_insert hin, sum_image (Sum.inl_injective.injOn), add_comm] at h ⊢
  simpa only [Sum.elim_inl, Sum.elim_inr,hz] using
    hp.flip hc (d ∘ Sum.inl) (d (.inr j)) h

omit [Fintype E] in
theorem LocalParity.left (hp : LocalParity k p B) (c : J → ℕ) :
    LocalParity k (Sum.elim p c) (B.image Sum.inl) := by
  intro d h
  rw [sum_image (Sum.inl_injective.injOn)] at h ⊢
  exact hp (d ∘ Sum.inl) h

#print axioms PairTriangle.join
#print axioms PairTriangle.half
#print axioms LocalParity.left

omit [Fintype E] [DecidableEq E] in
theorem local_of_sum (t : E → ℕ)
    (hp : ∀ e, k * t e ≤ 6 * p e ∧ 6 * p e + k * t e ≤ 6 * k)
    (hc : 6 ≤ ∑ e ∈ B, t e) : LocalParity k p B := by
  intro d _
  have h : k * (∑ e ∈ B, t e) ≤
      6 * ∑ e ∈ B, if d e then k - p e else p e := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro e _
    have := hp e
    split <;> omega
  have := Nat.mul_le_mul_left k hc
  omega

omit [DecidableEq V] in
theorem LocalParity.cut {u : V → Bool} {F : Finset E}
    (hl : LocalParity k p (univ.filter fun e => u (g e).1 ≠ u (g e).2))
    (hf : Odd (∑ e ∈ F, jump (u (g e).1) (u (g e).2))) :
    k ≤ ∑ e, (if e ∈ F then k - p e else p e) * jump (u (g e).1) (u (g e).2) := by
  let d (e : E) : Bool := decide (e ∈ F)
  have heq : (∑ e ∈ univ.filter (fun a => u (g a).1 ≠ u (g a).2), (d e).toNat) =
      ∑ e ∈ F, jump (u (g e).1) (u (g e).2) := by
    conv => rhs; rw [← univ_inter F, ← filter_mem_eq_inter]
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ F <;> simp [d,h,jump]
  specialize hl d (heq.symm ▸ hf)
  rw [sum_filter] at hl
  simpa only [d,decide_eq_true_eq,jump,ne_eq,ite_not,mul_ite,mul_one,mul_zero] using hl

#print axioms local_of_sum
#print axioms LocalParity.cut

end
end RailBridge.Paired
