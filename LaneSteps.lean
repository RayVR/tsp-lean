import TripleStep

/-!
# A second cover with the same return map

Before a return, apply a permutation and its inverse.
Each arc of the alternate cover can then connect two cycles.
A mixed cover can select the last move independently at each time.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

variable {V T K : Type} {P D R : Perm V} {a : V → K} {m : ℕ}

theorem fiber_power {g : T → Perm V} (h : ∀ t, (g t)^m = 1) :
    (prodCongrLeft g : Perm (V × T)) ^ m = 1 := by
  have he (v : V) (t : T) (n : ℕ) :
      ((prodCongrLeft g : Perm (V × T)) ^ n) (v,t) = ((g t ^ n) v,t) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',mul_apply,ih,prodCongrLeft_apply,pow_succ',mul_apply]
  apply Perm.ext
  rintro ⟨v,t⟩
  rw [he,h]
  rfl

private def phase (D : Perm V) : Fin 3 → Perm V
  | 0 => 1
  | 1 => D⁻¹
  | 2 => D

/-- Insert the detour before the step P. -/
def bent (P D : Perm V) : Perm (V × Fin 3) := tri P * prodCongrLeft (phase D)

@[simp] theorem bent_zero (P D : Perm V) (v : V) : bent P D (v,0) = (v,1) := rfl
@[simp] theorem bent_one (P D : Perm V) (v : V) : bent P D (v,1) = (D⁻¹ v,2) := rfl
@[simp] theorem bent_two (P D : Perm V) (v : V) : bent P D (v,2) = (P (D v),0) := rfl

theorem bent_power (P : Perm V) (h : D^m = 1) : ((tri P)⁻¹ * bent P D)^m = 1 := by
  rw [bent,inv_mul_cancel_left]
  apply fiber_power
  intro t
  fin_cases t
  · exact one_pow m
  · change (D⁻¹)^m = 1
    rw [inv_pow,h,_root_.inv_one]
  exact h

theorem bent_choice (h : Choice P (P*D) R) : Choice (tri P) (bent P D) (tri R) := by
  rintro ⟨v,i⟩
  fin_cases i <;> simp
  exact h v

private theorem two_links (h : Links P (P*D) a) (k : K) (f : V × Fin 3 → Bool)
    (ha : ∀ v, f (P v,0) = f (v,0))
    (hb : ∀ v, a v = k → f (P (D v),0) = f (P v,0))
    (hc : ∀ v, f (v,1) = f (v,0))
    (hd : ∀ v, ∃ w, f (v,2) = f (w,0)) : ∀ i j, f i = f j := by
  have he := h k (fun v => f (v,0)) ha fun v hv => (hb v hv).trans (ha v)
  have hw (x : V × Fin 3) : ∃ w, f x = f (w,0) := by
    rcases x with ⟨v,t⟩
    fin_cases t
    · exact ⟨v,rfl⟩
    · exact ⟨v,hc v⟩
    exact hd v
  intro i j
  obtain ⟨v,hv⟩ := hw i
  obtain ⟨w,hw'⟩ := hw j
  exact hv.trans ((he v w).trans hw'.symm)

theorem links_straight (h : Links P (P*D) a) :
    Links (tri P) (bent P D) (fun v => a v.1) := by
  intro k f hf hg
  refine two_links h k f ?_ ?_ (fun v => hf (v,0)) (fun v => ⟨P v,(hf (v,2)).symm⟩)
  · intro v
    exact (hf (v,2)).trans ((hf (v,1)).trans (hf (v,0)))
  intro v hv
  exact (hg (v,2) hv).trans (hf (v,2)).symm

theorem links_bent (h : Links P (P*D) a) :
    Links (bent P D) (tri P) (fun v => a v.1) := by
  intro k f hf hg
  refine two_links h k f ?_ ?_ (fun v => hf (v,0)) (fun v => ⟨P (D v),(hf (v,2)).symm⟩)
  · intro v
    have he := hf (D⁻¹ v,2)
    rw [bent_two,Perm.apply_inv_self] at he
    exact he.trans ((hf (v,1)).trans (hf (v,0)))
  intro v hv
  exact (hf (v,2)).trans (hg (v,2) hv).symm

#print axioms bent_power
#print axioms bent_choice
#print axioms links_straight
#print axioms links_bent

end
end RailBridge.Lanes
