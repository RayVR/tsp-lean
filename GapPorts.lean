import SwitchNetwork

/-!
# Local charge for four active ports

Each site has four active ports and four gaps.
Each selection uses `S` on two opposite gaps and `A` on the other two gaps.
-/

namespace CircuitSwitch

open Finset

noncomputable section

def useGap (b : Bool) (k : Fin 4) : Bool := if b then decide (k=0 ∨ k=2) else decide (k=1 ∨ k=3)
def gapPrice (S A : Fin 4 → ℝ) (b : Bool) : ℝ := ∑ k, if useGap b k then S k else A k

/-- Six times the local charge is less than or equal to the limit from `S`, `A` and `u`. -/
theorem gap_charge (S A u : Fin 4 → ℝ)
  (hl : ∀ k, u k ≤ S k - A k) (hr : ∀ k, u (k+1) ≤ S k - A k) :
  6 * charge (gapPrice S A true) (gapPrice S A false) ≤
    4 * (∑ k, S k) + 2 * (∑ k, A k) - ∑ k, u k := by
  have h0 := hl 0
  have h1 : u 1 ≤ S 0 - A 0 := hr 0
  have h2 := hl 2
  have h3 : u 3 ≤ S 2 - A 2 := hr 2
  have k1 := hl 1
  have k2 : u 2 ≤ S 1 - A 1 := hr 1
  have k3 := hl 3
  have k0 : u 0 ≤ S 3 - A 3 := hr 3
  have hT : gapPrice S A true = S 0 + A 1 + S 2 + A 3 := by
    rw [gapPrice, Fin.sum_univ_four]
    rfl
  have hF : gapPrice S A false = A 0 + S 1 + A 2 + S 3 := by
    rw [gapPrice, Fin.sum_univ_four]
    rfl
  rw [hT, hF, charge, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  rcases le_total (S 0 + A 1 + S 2 + A 3) (A 0 + S 1 + A 2 + S 3) with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith

#print axioms gap_charge

end

end CircuitSwitch

/-!
## Four active ports on a cycle

The set `M` contains the rails with two copies. No two of their ports are consecutive.
Each gap between active ports has one side or two sides.
-/

namespace CircuitSwitch

open Finset

variable {I E : Type} [DecidableEq E]

/-- The active ports occur once each. Their cyclic order skips the ports of doubled rails. -/
structure Gaps (C : Equiv.Perm (E × Bool)) (M : Finset E) (r : I × Fin 4 → E × Bool) : Prop where
  inj : Function.Injective r
  cover : ∀ z, z.1 ∉ M ↔ ∃ u, r u = z
  apart : ∀ z, z.1 ∈ M → (C z).1 ∉ M
  next : ∀ i k, (if (C (r (i,k))).1 ∈ M then C (C (r (i,k))) else C (r (i,k))) = r (i,k+1)

namespace Gaps

def rail (r : I × Fin 4 → E × Bool) (i : I) (k : Fin 4) : E := (r (i,k)).1

def tags (C : Equiv.Perm (E × Bool)) (z : E × Bool) : E × E := (z.1,(C z).1)

def cost {A : Type} [AddCommMonoid A] (C : Equiv.Perm (E × Bool)) (M : Finset E)
    (r : I × Fin 4 → E × Bool) (w : E × Bool → A) (z : I × Fin 4) : A :=
  w (r z) + if (C (r z)).1 ∈ M then w (C (r z)) else 0

noncomputable def tip (C : Equiv.Perm (E × Bool)) (w : E × Bool → ℝ) (z : E × Bool) : ℝ :=
  min (w (C.symm z)) (w z)

noncomputable def fee (C : Equiv.Perm (E × Bool)) (M : Finset E)
    (r : I × Fin 4 → E × Bool) (w : E × Bool → ℝ) (z : I × Fin 4) : ℝ :=
  if (C (r z)).1 ∈ M then tip C w (C (r z)) else 0

noncomputable def price (C : Equiv.Perm (E × Bool)) (M : Finset E)
    (r : I × Fin 4 → E × Bool) (w : E × Bool → ℝ) (i : I) : Bool → ℝ :=
  gapPrice (fun k => cost C M r w (i,k)) (fun k => fee C M r w (i,k))

variable {C : Equiv.Perm (E × Bool)} {M : Finset E} {r : I × Fin 4 → E × Bool}

theorem single (h : Gaps C M r) (z) : (r z).1 ∉ M := (h.cover _).mpr ⟨z,rfl⟩

theorem marked (h : Gaps C M r) (z : E × Bool) (hz : z.1 ∈ M) : ∃ u, C (r u) = z := by
  have hn : (C.symm z).1 ∉ M := fun hm => h.apart _ hm (by simpa using hz)
  obtain ⟨u,hu⟩ := (h.cover _).mp hn
  exact ⟨u,by rw [hu,C.apply_symm_apply]⟩

variable [Fintype I] [DecidableEq I]

def used (d : I → Bool) : Finset (I × Fin 4) :=
  univ.filter fun z => useGap (d z.1) z.2

def sides (C : Equiv.Perm (E × Bool)) (M : Finset E)
    (r : I × Fin 4 → E × Bool) (d : I → Bool) : Finset (E × Bool) :=
  ((used d).image r) ∪ (((used d).filter fun z => (C (r z)).1 ∈ M).image (C ∘ r))

end Gaps

end CircuitSwitch
