import ReserveOmission
import IntegralLoads

/-!
# A common list of reserves for all prices

Use a signed price to control both inclusion and exclusion of
each edge. The same list then handles every request on the pins.
-/

namespace CutParityLaw.Six

open Finset RailBridge PathPair
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {p : Pattern}

/-- Exactly half of the reserves contain each edge. The initial sets are
fixed before the selection of the second row of boundary parities. -/
theorem uniform_reserve {M : E → ℕ} (h : ∀ w, Ready g a p M w) :
    ∃ k : ℕ, 0 < k ∧ ∃ (H : Fin k × Bool → Fin 3 → E → ℕ) (R : Fin k × Bool → E → ℕ),
      (∀ i, Responds g a p (H i) (R i)) ∧ (∀ i, H i 0 = M) ∧ ∀ e, (∑ i, R i e) = k := by
  classical
  let Y := {u : E → Bool // ∃ H, Responds g a p H (fun e => (u e).toNat) ∧ H 0 = M}
  let L (y : Y) (b : Bool × E) := (decide (y.val b.2 = b.1)).toNat
  have hw (w : Bool × E → ℝ) (_ : ∀ b, 0 ≤ w b) : ∃ y : Y,
      (∑ b, (L y b : ℝ) * w b) ≤ ∑ b, ((1 : ℕ) : ℝ) / (2 : ℕ) * w b := by
    obtain ⟨H,R,hR,h₀,hcost⟩ := h (fun e => w (true,e) - w (false,e))
    let u (e) := decide (R e = 1)
    have hu : (fun e => (u e).toNat) = R := by
      funext e
      have := hR.bound e
      unfold u
      by_cases h₁ : R e = 1
      · simp [h₁]
      simp [show R e = 0 by omega]
    let y : Y := ⟨u,H,by rw [hu]; exact ⟨hR,h₀⟩⟩
    refine ⟨y,?_⟩
    have he (e) : (L y (true,e) : ℝ) * w (true,e) + (L y (false,e) : ℝ) * w (false,e) =
        (w (true,e) - w (false,e)) * R e + w (false,e) := by
      rw [← congrFun hu e]
      change (((decide (u e = true)).toNat : ℝ) * _ + ((decide (u e = false)).toNat : ℝ) * _) = _
      cases u e <;> simp
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,he,Nat.cast_ofNat,Nat.cast_one]
    simp only [price,sum_sub_distrib,sum_add_distrib,← mul_sum] at hcost ⊢
    linarith
  obtain ⟨k,hk,y,hy⟩ := uniform_load 2 (by decide) L (fun _ => 1) hw
  let σ : Fin k × Bool ≃ Fin (2*k) := Fintype.equivOfCardEq (by simp [mul_comm])
  choose H hH hfix using fun i => (y (σ i)).property
  refine ⟨k,hk,H,_,hH,hfix,fun e => ?_⟩
  have h₁ := hy (true,e)
  have h₀ := hy (false,e)
  have hsum : (∑ j, L (y j) (true,e)) + (∑ j, L (y j) (false,e)) = 2 * k := by
    rw [← sum_add_distrib]
    have he (j) : L (y j) (true,e) + L (y j) (false,e) = 1 := by
      exact (show ∀ b : Bool, (decide (b = true)).toNat + (decide (b = false)).toNat = 1
        by decide) _
    simp [he]
  have hval (j) : ((y j).val e).toNat = L (y j) (true,e) := by simp [L]
  simp_rw [hval]
  rw [Equiv.sum_comp σ (fun j => L (y j) (true,e))]
  omega

#print axioms uniform_reserve

end
end CutParityLaw.Six
