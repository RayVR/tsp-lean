import BundleIntervals
import PortQuotas

/-!
# Insert the two orders in the cycles of visits

Each label i has its own finite set of new labels. The last
side of each order leaves the interval. Its new end is the
first label in the next interval of the exterior permutation.
-/

namespace RailBridge.Bundle

open Finset Subdivision.LineCore
noncomputable section

variable {I : Type} {V : I → Type} [∀ i, DecidableEq (V i)]
    (R : Equiv.Perm (I × Bool)) (P : ∀ i, Bool → Equiv.Perm (V i)) (a : ∀ i, Bool → V i)

/-- The port where an interval ends. -/
def last (p : I × Bool) : (Σ i, V i) × Bool := (⟨p.1,a p.1 p.2⟩,p.2)

private def jump (R : Equiv.Perm (I × Bool)) (a : ∀ i, Bool → V i)
    (q : (Σ i, V i) × Bool) :=
  if q.1.2 = a q.1.1 q.2 then last a (R (q.1.1,q.2)) else q

private theorem jump_last (p : I × Bool) : jump R a (last a p) = last a (R p) := by
  simp [jump,last]

private theorem jump_inside {i : I} {v : V i} {s : Bool} (h : v ≠ a i s) :
    jump R a (⟨i,v⟩,s) = (⟨i,v⟩,s) := if_neg h

private def splice : Equiv.Perm ((Σ i, V i) × Bool) where
  toFun := jump R a
  invFun := jump R.symm a
  left_inv := by
    rintro ⟨⟨i,v⟩,s⟩
    by_cases h : v = a i s
    · subst v
      change jump R.symm a (jump R a (last a (i,s))) = _
      rw [jump_last,jump_last,R.symm_apply_apply]
      rfl
    rw [jump_inside _ _ h,jump_inside _ _ h]
  right_inv := by
    rintro ⟨⟨i,v⟩,s⟩
    by_cases h : v = a i s
    · subst v
      change jump R a (jump R.symm a (last a (i,s))) = _
      rw [jump_last,jump_last,R.apply_symm_apply]
      rfl
    rw [jump_inside _ _ h,jump_inside _ _ h]

private def advance (P : ∀ i, Bool → Equiv.Perm (V i)) :
    Equiv.Perm ((Σ i, V i) × Bool) where
  toFun p := (⟨p.1.1,P p.1.1 p.2 p.1.2⟩,p.2)
  invFun p := (⟨p.1.1,(P p.1.1 p.2).symm p.1.2⟩,p.2)
  left_inv := by rintro ⟨⟨i,v⟩,s⟩; simp
  right_inv := by rintro ⟨⟨i,v⟩,s⟩; simp

/-- Insert both intervals of every bundle at once. -/
def rotation : Equiv.Perm ((Σ i, V i) × Bool) := (splice R a).trans (advance P)

theorem exit (p : I × Bool) : rotation R P a (last a p) =
    (⟨(R p).1,P (R p).1 (R p).2 (a (R p).1 (R p).2)⟩,(R p).2) := by
  change advance P (jump R a (last a p)) = _
  rw [jump_last]
  rfl

theorem internal (i : I) (s : Bool) (v : V i) (hv : v ≠ a i s) :
    rotation R P a (⟨i,v⟩,s) = (⟨i,P i s v⟩,s) := by
  change advance P (jump R a (⟨i,v⟩,s)) = _
  rw [jump,if_neg hv]
  rfl

theorem rotation_ne (hR : ∀ p, p.1 ≠ (R p).1)
    (h : ∀ i s (u : V i → Bool), PathSubtour.Nonconstant u →
      ∃ v, u v = true ∧ u (P i s v) = false) :
    ∀ p, p.1 ≠ (rotation R P a p).1 := by
  rintro ⟨⟨i,v⟩,s⟩
  by_cases hv : v = a i s
  · subst v
    change _ ≠ (rotation R P a (last a (i,s))).1
    rw [exit]
    exact fun he => hR (i,s) (congrArg Sigma.fst he)
  rw [internal R P a i s v hv]
  intro he
  have heq : v = P i s v := eq_of_heq (Sigma.mk.inj he).2
  have hn : PathSubtour.Nonconstant (fun w : V i => decide (w = v)) :=
    ⟨v,a i s,by simp [Ne.symm hv]⟩
  obtain ⟨w,hw,hf⟩ := h i s _ hn
  have hwv : w = v := of_decide_eq_true hw
  simp [hwv,← heq] at hf

/-- The local count is zero at the last side of each interval. -/
def place (a : ∀ i, Bool → V i) (f : ∀ i, V i × Bool → ℕ) (c : I × Bool → ℕ)
    (p : (Σ i, V i) × Bool) : ℕ :=
  f p.1.1 (p.1.2,p.2) + if p.1.2 = a p.1.1 p.2 then c (p.1.1,p.2) else 0

theorem entry (f : ∀ i, V i × Bool → ℕ) (c : I × Bool → ℕ)
    (hf : ∀ i s, f i (a i s,s) = 0) (i : I) (s : Bool) (v : V i) :
    place a f c ((rotation R P a).symm (⟨i,v⟩,s)) =
      f i ((P i s).symm v,s) +
        if (P i s).symm v = a i s then c (R.symm (i,s)) else 0 := by
  change place a f c (jump R.symm a (⟨i,(P i s).symm v⟩,s)) = _
  by_cases hv : (P i s).symm v = a i s
  · rw [hv]
    change place a f c (jump R.symm a (last a (i,s))) = _
    rw [jump_last]
    simp [place,last,hf]
  rw [jump_inside _ _ hv]
  simp [hv,place]

local notation "𝔽" => ZMod 2

/-- Combine the two internal incidence counts with the exterior bits. -/
theorem place_bit (f : ∀ i, V i × Bool → ℕ) (c : I × Bool → ℕ)
    (hf : ∀ i s, f i (a i s,s) = 0) (i : I) (s : Bool) (v : V i) (r : Row) (z : 𝔽)
    (ho : (c (i,s) : 𝔽) = if finish r s then 1 else 0)
    (hi : (c (R.symm (i,s)) : 𝔽) = if start r s then 1 else 0)
    (he : (f i (v,s) : 𝔽) + (f i ((P i s).symm v,s) : 𝔽) +
        (if v = a i s ∧ finish r s = true then 1 else 0) +
        (if (P i s).symm v = a i s ∧ start r s = true then 1 else 0) = z) :
    portBit (rotation R P a) (place a f c) (⟨i,v⟩,s) = if z = 1 then 1 else 0 := by
  have hv : z.val = if z = 1 then 1 else 0 :=
    (show ∀ x : 𝔽, x.val = if x = 1 then 1 else 0 by decide) _
  rw [← hv,portBit,entry R P a f c hf,← ZMod.val_natCast]
  apply congrArg ZMod.val
  dsimp only [place]
  simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,ho,hi,← ite_and]
  rw [add_add_add_comm,← add_assoc,he]

variable [Fintype I] [∀ i, Fintype (V i)]

theorem place_connected (f : ∀ i, V i × Bool → ℕ) (c : I × Bool → ℕ)
    (hc : Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < c p))
    (hz : ∀ i s, f i (a i s,s) = 0)
    (hf : ∀ i (u : V i → Bool), (∀ v s, 0 < f i (v,s) → u v = u (P i s v)) →
      ∀ v w, u v = u w) :
    Connected (fun p => (p.1,(rotation R P a p).1)) (univ.filter fun p => 0 < place a f c p) := by
  intro u hu
  let w (i : I) := u ⟨i,a i false⟩
  have he (i) (v : V i) : u ⟨i,v⟩ = w i := by
    apply hf i (fun z => u ⟨i,z⟩) _ v (a i false)
    intro z s hp
    have hn : z ≠ a i s := by rintro rfl; simp [hz] at hp
    have h := hu (⟨i,z⟩,s) (mem_filter.mpr ⟨mem_univ _,by simpa [place,hn] using hp⟩)
    dsimp only at h
    rw [internal R P a i s z hn] at h
    exact h
  have hw : ∀ i j, w i = w j := by
    apply hc w
    intro p hp
    have h := hu (last a p)
      (mem_filter.mpr ⟨mem_univ _,by simpa [place,last,hz] using (mem_filter.mp hp).2⟩)
    change u ⟨p.1,a p.1 p.2⟩ = u (rotation R P a (last a p)).1 at h
    rw [exit,he,he] at h
    exact h
  rintro ⟨i,v⟩ ⟨j,z⟩
  rw [he,he,hw i j]

#print axioms rotation_ne
#print axioms place_connected

end
end RailBridge.Bundle
