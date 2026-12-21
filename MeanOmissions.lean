import FractionalShore
import CorrectionMass
import OmissionAverage
import WalkAverage

/-!
# The mean of the omitted edges can pay for a tree

Let `y` be the mean edge use of connected even sets.
The first tour costs at most the price of `y`.
The same vector supplies the parity correction for a connection on `W`.
For the half-integral point, the connection uses the mean of the omitted edges.
-/

namespace RailBridge.Uniform

open Finset

variable {V E I : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] [Fintype I]

/-- For real weights `b`, use a connection of weight at most `2b - y`. -/
theorem mean_reserve (r : V) (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (X : I → Finset E) (hc : ∀ i, Connected g (X i)) (he : ∀ i, EvenState g (X i))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (W : Finset V) (hne : W.Nonempty) (hd : ∀ i, (X i)ᶜ ⊆ inside g W)
    (hi : ∀ e, (g e).1 ∉ W → (g e).2 ∈ W)
    (h4 : ∀ v ∉ W, (border g {v}).card = 4)
    (b x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hw : ∀ e, x e ≠ 0 → (g e).1 ∈ W ∧ (g e).2 ∈ W)
    (hpart : ∀ t : V → V, ((W.image t).card : ℝ) ≤ 1 +
      ∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0)
    (hprice : ∀ e, x e + Use p X e ≤ 2 * b e) :
    TourBudget g r (fun e => 4 / 3 * b e) := by
  obtain ⟨hn, hq, hcut⟩ := correction_mass g X hc he p hp h1 W hd h4
  have hz (e) (hu : (g e).1 ∈ Wᶜ) (hv : (g e).2 ∈ Wᶜ) : Use p X e = 0 :=
    False.elim (mem_compl.mp hv (hi e (mem_compl.mp hu)))
  have hjoin := fractional_shore r g hl W W hne x hx hw (by simp) (by simp) hpart
    (Use p X) hn hq hz hcut
  apply walk_average r g X hc he p hp h1 (fun e => 2 * x e + Use p X e) b
  · convert hjoin using 1
    ext e
    ring
  · intro e
    linarith [hprice e]

#print axioms mean_reserve

/-- The test uses the mean number of omitted edges between parts of each partition of `W`. -/
theorem mean_omissions (r : V) (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (X : I → Finset E) (hc : ∀ i, Connected g (X i)) (he : ∀ i, EvenState g (X i))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (W : Finset V) (hne : W.Nonempty) (hd : ∀ i, (X i)ᶜ ⊆ inside g W)
    (hi : ∀ e, (g e).1 ∉ W → (g e).2 ∈ W)
    (h4 : ∀ v ∉ W, (border g {v}).card = 4)
    (hpart : ∀ t : V → V, ((W.image t).card : ℝ) ≤ 1 +
      ∑ i, p i * (((X i)ᶜ.filter fun e => t (g e).1 ≠ t (g e).2).card : ℝ)) :
    TourBudget g r (fun _ => 2 / 3) := by
  obtain ⟨hx, hw, ht, hf⟩ := omission_average g X p hp h1 W hd hpart
  have h := mean_reserve r g hl X hc he p hp h1 W hne hd hi h4 (fun _ => 1/2)
    (Use p fun i => (X i)ᶜ) hx hw ht (fun e => by rw [add_comm, hf e]; norm_num)
  convert h using 1
  ext
  norm_num

#print axioms mean_omissions

end RailBridge.Uniform
