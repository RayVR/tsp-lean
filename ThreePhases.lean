import LaneClock

/-!
# Three permitted changes of lane

At all other times the selected permutation advances along the original lane.
An invariant function returns to its initial value after one circuit of the clock.
The two middle intervals determine its full profile.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

variable {K : Type} [Fintype K] [DecidableEq K] {a b c : Time K}

private def step (a b c t : Time K) : Perm (Option K) :=
  if t = a ∨ t = b ∨ t = c then changeLane t else 1

/-- Use the alternate move at the three selected times. -/
def route (a b c : Time K) : Perm (Option K × Time K) :=
  clock K * prodCongrLeft (step a b c)

theorem route_choice (a b c : Time K) :
    Choice (clock K) (clock K * change K) (route a b c) := by
  rintro ⟨x,t⟩
  rw [route,mul_apply,prodCongrLeft_apply,step]
  split
  · exact Or.inr rfl
  exact Or.inl rfl

private def travel (a b c t : Time K) : Perm (Option K) :=
  if t ≤ a then 1 else if t ≤ b then changeLane a else
    if t ≤ c then changeLane b * changeLane a else
      changeLane c * (changeLane b * changeLane a)

private theorem travel_succ (ha : a < b) (hb : b < c) (t : Fin (2 * Fintype.card (K × K))) :
    travel a b c t.succ = step a b c t.castSucc * travel a b c t.castSucc := by
  have hs (z : Time K) : t.succ ≤ z ↔ t.castSucc < z := Iff.rfl
  simp only [travel,step,hs]
  rcases lt_trichotomy t.castSucc a with h|h|h
  · simp [h,h.le,h.ne,(h.trans ha).ne,((h.trans ha).trans hb).ne]
  · subst a
    simp [ha]
  rcases lt_trichotomy t.castSucc b with h'|h'|h'
  · simp [h.not_le,h.asymm,h.ne',h',h'.le,h'.ne,(h'.trans hb).ne]
  · subst b
    simp [h.not_le,h.asymm,hb]
  rcases lt_trichotomy t.castSucc c with he|he|he
  · simp [h.not_le,h.asymm,h.ne',h'.not_le,h'.asymm,h'.ne',he,he.le,he.ne]
  · subst c
    simp [h.not_le,h.asymm,h'.not_le,h'.asymm]
  simp [h.not_le,h.asymm,h.ne',h'.not_le,h'.asymm,h'.ne',he.not_le,he.asymm,he.ne']

variable {A : Type} {f : Option K × Time K → A}

private theorem travel_eq (ha : a < b) (hb : b < c)
    (hf : ∀ p, f (route a b c p) = f p) (x : Option K) (t : Time K) :
    f (travel a b c t x,t) = f (x,0) := by
  induction t using Fin.induction with
  | zero => rw [travel,if_pos (Fin.zero_le _),one_apply]
  | succ t ih =>
    have he := hf (travel a b c t.castSucc x,t.castSucc)
    rw [route,mul_apply,prodCongrLeft_apply,clock_apply,
      show finRotate _ t.castSucc = t.succ from finRotate_of_lt t.isLt] at he
    rw [travel_succ ha hb,mul_apply,he,ih]

theorem route_return (ha : a < b) (hb : b < c) (hc : c < Fin.last (2 * Fintype.card (K × K)))
    (hf : ∀ p, f (route a b c p) = f p) (x : Option K) :
    f (changeLane c (changeLane b (changeLane a x)),0) = f (x,0) := by
  let z := Fin.last (2 * Fintype.card (K × K))
  have he := hf (travel a b c z x,z)
  rw [route,mul_apply,prodCongrLeft_apply,clock_apply,finRotate_last,travel_eq ha hb hf] at he
  have h₁ : a < z := ha.trans (hb.trans hc)
  have h₂ : b < z := hb.trans hc
  have h₃ : c < z := hc
  simp only [step,h₁.ne',h₂.ne',h₃.ne',or_self,if_false,one_apply,travel,
    h₁.not_le,h₂.not_le,h₃.not_le] at he
  exact he

theorem route_profile (ha : a < b) (hb : b < c) (hc : c < Fin.last (2 * Fintype.card (K × K)))
    (hf : ∀ p, f (route a b c p) = f p)
    (hp : ∀ x, f (changeLane b (changeLane a x),0) = f (x,0)) (x : Option K) (t : Time K) :
    f (x,t) = if a < t ∧ t ≤ b then f ((changeLane a)⁻¹ x,0) else f (x,0) := by
  let y := (travel a b c t)⁻¹ x
  have he := travel_eq ha hb hf y t
  rw [show travel a b c t y = x from Perm.apply_inv_self _ _] at he
  rw [he]
  have he' : travel a b c t y = x := Perm.apply_inv_self _ _
  conv => rhs; rw [← he']
  by_cases h : t ≤ a
  · rw [travel,if_pos h,if_neg (fun hv => hv.1.not_le h),one_apply]
  by_cases h' : t ≤ b
  · rw [travel,if_neg h,if_pos h',if_pos ⟨lt_of_not_ge h,h'⟩,Perm.inv_apply_self]
  rw [travel,if_neg h,if_neg h',if_neg (fun hv => h' hv.2)]
  split
  · exact (hp y).symm
  exact (route_return ha hb hc hf y).symm

#print axioms route_return
#print axioms route_profile

end
end RailBridge.Lanes
