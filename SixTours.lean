import MatchedTours
import RailRigidity

/-!
# Six tours and a double cover

For long triangle expansions, real weights on at most six tours suffice
if and only if six perfect matchings cover each edge two times.
With at most five tours, three disjoint perfect matchings are necessary.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def Supported {V : Type} [Fintype V] (r : V) (x : V → V → ℝ) (b : ℕ) : Prop :=
  ∃ m ≤ b, ∃ (l : Fin m → List V) (w : Fin m → ℝ), Fixed r x l w

variable [Nonempty I]
variable {R : Equiv.Perm (I × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (hs : Simple R)

include hR h4 htri hs

section
variable (hn : 64 * Fintype.card I + 18 ≤ n)
include hn
variable {V : Type} [Fintype V] {r : V} {x : V → V → ℝ} (hp : RailProjection n R x)
include hp

omit [Nonempty I] in
private theorem matching_cap {m : ℕ} {l : Fin m → List V} {w : Fin m → ℝ}
    (h : Fixed r x l w) :
    ∃ D : Fin m → Finset I, (∀ j, Matching R (D j)) ∧ ∀ i,
      (∑ j, w j * if i ∈ D j then 1 else 0) ≤ (3 : ℝ) / 8 := by
  obtain ⟨D, hd, he⟩ := Fixed.matchings hR h4 htri hs h hp (by omega)
  refine ⟨D, hd, fun i => ?_⟩
  have hn' : 64 * (Fintype.card I : ℝ) + 18 ≤ n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show 0 < 3 * ((n : ℝ) - 2) by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)])
  linarith only [hn', he i]

theorem Supported.six_cover (h : Supported r x 6) : Cover R 2 := by
  obtain ⟨m, hm, l, w, hf⟩ := h
  obtain ⟨D, hd, hcap⟩ := matching_cap hR h4 htri hs hn hp hf
  exact six_matching_cover R D w hf.2.1 hf.2.2.1 hd (by simpa using hm) hcap

theorem Supported.five_cover (h : Supported r x 5) : Cover R 1 := by
  obtain ⟨m, hm, l, w, hf⟩ := h
  obtain ⟨D, hd, hcap⟩ := matching_cap hR h4 htri hs hn hp hf
  rcases matching_rigidity R D w hf.2.1 hf.2.2.1 hd (by simp; omega) hcap with h | h
  · exact h
  · have he := h.1
    rw [Fintype.card_fin] at he
    omega

end

variable {r : City I n} {x : City I n → City I n → ℝ} (hv : Value r R x)
include hv

theorem six_tours_iff (hn : 64 * Fintype.card I + 18 ≤ n) : Supported r x 6 ↔ Cover R 2 := by
  refine ⟨Supported.six_cover hR h4 htri hs hn hv.projection, ?_⟩
  intro h
  obtain ⟨l, hf⟩ := Cover.tours hR h4 htri h hv (by decide) (by omega)
  exact ⟨6, le_rfl, l, _, hf⟩

theorem five_tours_iff (hn : 64 * Fintype.card I + 18 ≤ n) : Supported r x 5 ↔ Cover R 1 := by
  refine ⟨Supported.five_cover hR h4 htri hs hn hv.projection, ?_⟩
  intro h
  obtain ⟨l, hf⟩ := Cover.tours hR h4 htri h hv (by decide) (by omega)
  exact ⟨3, by decide, l, _, hf⟩

#print axioms six_tours_iff
#print axioms five_tours_iff

end
end RailBridge.Subdivision
