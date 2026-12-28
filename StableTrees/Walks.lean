import StableTrees.Select
import StableTrees.Divide
import FactorBridges.Walks

/-!
# Three walks with any number of cycles in each factor

The difference between the factors matters. The first one needs
wide cuts for the choice of the connectors. The second needs width eight.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired CycleMidpoint
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r K L : ℕ} {e f : E} {A S : Finset E} {U W : Finset V}

open FactorBridges
variable [Fintype V] {C D : Finset V}

open scoped Classical

def width (K : ℕ) := 4 * 8 ^ (10*K+1+1+(10*K+1))

/-- Each walk has positive even degree at every vertex.
Pairs from different factors have odd total use twice. -/
theorem three_walks [Nonempty V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Layers.Expands g K) (h6 : SixCuts g) (ht : FactorSwap.Girth g 4)
    (ha : ∀ v, (A ∩ star g v).card = 2)
    (hw : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, (g e).1 ∈ U ↔ (g e).2 ∈ U) → width K ≤ (border g U).card)
    (hb : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ Aᶜ, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 8 ≤ (border g U).card) :
    ∃ f : Fin 3 → E → ℕ,
      (∀ j v, Even (∑ e ∈ star g v, f j e)) ∧
      (∀ j, Connected g (univ.filter fun e => 0 < f j e)) ∧
      (∀ j e, f j e ≤ 2) ∧ (∀ e, (∑ j, f j e) = 2) ∧
      ∀ a b, ¬ (a ∈ A ↔ b ∈ A) → (univ.filter fun j => Odd (f j a + f j b)).card = 2 := by
  obtain ⟨S,hS,hc,hs⟩ := select (r := 10*K+1) hg hl hw
  exact walks_of_residual ha hS hc (divide hg hl hx (Nat.lt_succ_self _) hs h6 ht ha hS hb)

omit [DecidableEq E] in
/-- If both sides contain more than K times T vertices, the cut has at least T edges.
Use a strict inequality to include K equal to zero. -/
theorem large_sides {t : ℕ}
    (hx : Layers.Expands g K) (hu : K*t < U.card) (hv : K*t < Uᶜ.card) :
    t ≤ (border g U).card := by
  have h : min U.card Uᶜ.card ≤ K * (border g U).card := by
    rcases le_total U.card Uᶜ.card with h|h
    · exact (min_le_left _ _).trans (expand hx h)
    have hh := expand (W := Uᶜ) hx (by rwa [compl_compl])
    rw [show border g Uᶜ = border g U by ext; simp [not_iff_not]] at hh
    exact (min_le_right _ _).trans hh
  by_contra! hn
  exact absurd (h.trans (Nat.mul_le_mul_left _ hn.le)) (not_le_of_gt (lt_min hu hv))

theorem no_small_cut (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Layers.Expands g K) (ht : FactorSwap.Girth g L) (hm : K*6 < L) : SixCuts g := by
  intro U hu hv
  rw [← card_border_boundary]
  have small (W : Finset V) (hW : 2 ≤ W.card) (h : W.card < L) :
      6 ≤ (border g W).card := by
    have := count hg hl W
    have := ht W (card_pos.mp (by omega)) h
    omega
  by_cases h : U.card < L
  · exact small U hu h
  by_cases h' : Uᶜ.card < L
  · rw [show border g U = border g Uᶜ by ext; simp [not_iff_not]]
    exact small Uᶜ hv h'
  exact large_sides hx (by omega) (by omega)

theorem closed_width {t : ℕ} (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Layers.Expands g K) (ht : FactorSwap.Girth g L) (hm : K*t < L)
    (ha : ∀ v, (A ∩ star g v).card = 2) (U : Finset V) (hu : U.Nonempty) (hv : U ≠ univ)
    (hc : ∀ e ∈ A, (g e).1 ∈ U ↔ (g e).2 ∈ U) : t ≤ (border g U).card := by
  have hb : A ∩ border g U = ∅ :=
    eq_empty_iff_forall_not_mem.mpr fun e he =>
      mem_border.mp (mem_inter.mp he).2 (hc e (mem_inter.mp he).1)
  have h (W : Finset V) (hn : W.Nonempty) (hw : A ∩ border g W = ∅) : K*t < W.card := by
    by_contra! hl'
    have hh := (short_exit hg hl ha ht hn (hl'.trans_lt hm)).2
    simp [hw] at hh
  exact large_sides hx (h U hu hb) (h Uᶜ (nonempty_iff_ne_empty.mpr (by simpa using hv))
    (by rw [show border g Uᶜ = border g U by ext; simp [not_iff_not]]; exact hb))

/-- This bound depends only on the expansion constant. -/
def threshold (K : ℕ) := 4 + K * max 8 (width K)

/-- One girth threshold works for each choice of the two factors. -/
theorem large_girth [Nonempty V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Layers.Expands g K) (ht : FactorSwap.Girth g (threshold K))
    (ha : ∀ v, (A ∩ star g v).card = 2) :
    ∃ f : Fin 3 → E → ℕ,
      (∀ j v, Even (∑ e ∈ star g v, f j e)) ∧
      (∀ j, Connected g (univ.filter fun e => 0 < f j e)) ∧
      (∀ j e, f j e ≤ 2) ∧ (∀ e, (∑ j, f j e) = 2) ∧
      ∀ a b, ¬ (a ∈ A ↔ b ∈ A) → (univ.filter fun j => Odd (f j a + f j b)).card = 2 := by
  have h (t) (h : t ≤ max 8 (width K)) : K*t < threshold K :=
    (Nat.mul_le_mul_left _ h).trans_lt (Nat.lt_add_of_pos_left (by decide))
  refine three_walks hg hl hx (no_small_cut hg hl hx ht (h _ (by omega))) ?_ ha
    (closed_width hg hl hx ht (h _ (le_max_right _ _)) ha)
    (closed_width hg hl hx ht (h _ (le_max_left _ _)) (other_factor hg ha))
  exact fun U hn hu => ht U hn (hu.trans_le (Nat.le_add_right _ _))

#print axioms three_walks
#print axioms large_girth

end
end RailBridge.StableTrees
