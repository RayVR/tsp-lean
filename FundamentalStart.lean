import FundamentalCopies
import MatchSwitch

/-!
# Internal matching circles

The internal matchings give one circle in each city fiber.
-/

namespace FundamentalMatch

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertical matching between the two Boolean copies. -/
def internalFlip {m : V → V → ℕ} (p : Node m) : Node m :=
  ⟨p.1, p.2.1, !p.2.2⟩

/-- The alternating matching induced by a permutation of each port set. -/
def internalLink {m : V → V → ℕ} (σ : ∀ v, Equiv.Perm (Port m v))
    (p : Node m) : Node m :=
  if p.2.2 then ⟨p.1, σ p.1 p.2.1, false⟩
  else ⟨p.1, (σ p.1).symm p.2.1, true⟩

omit [Fintype V] [DecidableEq V] in
theorem internalFlip_matching {m : V → V → ℕ} :
    IsMatching (internalFlip : Node m → Node m) := by
  constructor
  · intro p
    rcases p with ⟨v, i, b⟩
    cases b <;> rfl
  · intro p h
    rcases p with ⟨v, i, b⟩
    cases b <;> simp [internalFlip] at h

omit [Fintype V] [DecidableEq V] in
theorem internalLink_matching {m : V → V → ℕ}
    (σ : ∀ v, Equiv.Perm (Port m v)) : IsMatching (internalLink σ) := by
  constructor
  · intro p
    rcases p with ⟨v, i, b⟩
    cases b <;> simp [internalLink]
  · intro p h
    rcases p with ⟨v, i, b⟩
    cases b <;> simp [internalLink] at h

omit [Fintype V] [DecidableEq V] in
theorem internalFlip_internal {m : V → V → ℕ} :
    Internal city (internalFlip : Node m → Node m) := fun _ ↦ rfl

omit [Fintype V] [DecidableEq V] in
theorem internalLink_internal {m : V → V → ℕ}
    (σ : ∀ v, Equiv.Perm (Port m v)) : Internal city (internalLink σ) := by
  intro p
  rcases p with ⟨v, i, b⟩
  cases b <;> rfl

/-- A cyclic order on the ports connects the two copies in each city. -/
theorem exists_internal_start (m : V → V → ℕ) :
    ∃ M H : Node m → Node m,
      IsMatching M ∧ IsMatching H ∧ Internal city M ∧ Internal city H ∧
        FiberConnected city M H := by
  choose σ hσ _ using fun v => (univ : Finset (Port m v)).exists_cycleOn
  refine ⟨internalFlip, internalLink σ, internalFlip_matching,
    internalLink_matching σ, internalFlip_internal, internalLink_internal σ, ?_⟩
  intro b hbFlip hbLink p q hpq
  rcases p with ⟨v, i, s⟩
  rcases q with ⟨w, j, t⟩
  change v = w at hpq
  subst w
  let color := fun (k : Port m v) (u : Bool) => b ⟨v, k, u⟩
  have he (k) (u : Bool) : color k u = color k false := by
    cases u
    · rfl
    exact hbFlip ⟨v,k,false⟩
  have hnext (k) : color (σ v k) false = color k false :=
    (hbLink ⟨v,k,true⟩).trans (he k true)
  obtain ⟨n, _, hn⟩ := (hσ v).exists_pow_eq (mem_univ i) (mem_univ j)
  have hp (l : ℕ) : color ((σ v ^ l) i) false = color i false := by
    induction l with
    | zero => rfl
    | succ l ih => rw [pow_succ', Equiv.Perm.mul_apply, hnext, ih]
  exact (he i s).trans ((hn ▸ hp n : color j false = color i false).symm.trans (he j t).symm)

#print axioms internalFlip_matching
#print axioms internalLink_matching
#print axioms exists_internal_start

end

end FundamentalMatch
