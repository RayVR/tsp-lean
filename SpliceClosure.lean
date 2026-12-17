import SpliceMetric
import SplicePrice
import ArmPrice

/-!
# Half-integral cuts for the splice

Delete one vertex on each side.
Connect the two stars with product weights of total mass two.
-/

namespace HalfCuts
open Finset FractionalCuts

theorem Feasible.splice {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {x : Option A → Option A → ℝ} {y : Option B → Option B → ℝ}
    (hx : Feasible x) (hy : Feasible y) (hn : 3 ≤ Fintype.card (Option A))
    (hn' : 3 ≤ Fintype.card (Option B)) :
    Feasible (HalfCuts.splice x y) := by
  apply of_even (splice_feasible hx.1 hy.1) _ (splice_price hx hy hn hn')
  rw [Fintype.card_sum]
  simp only [Fintype.card_option] at hn hn'
  omega

/-- Each rounded bound holds when vertices split into nonempty sets. -/
theorem pull_price {V W : Type} [DecidableEq V] [Fintype V]
    [Fintype W] [DecidableEq W] {x : W → W → ℝ}
    (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card W)
    {k : ℕ} (hk : 0 < k) (hr : Denominator k x)
    (M : Multiset (Finset V)) (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum M a b)) (f : W → V) (hf : Function.Surjective f) :
    ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (fun a b => treePrice M k (f a) (f b)) x := by
  have hz (v : V) : ∃ w, lengthSum M (f w) v = 0 := by
    obtain ⟨w,rfl⟩ := hf v
    exact ⟨w,by simp [lengthSum,across]⟩
  simpa [treePrice,halfDist,armPrice] using
    hr.arms hx hn hk M hm f hz (fun _ => 0) (fun a b => he (f a) (f b))

#print axioms Feasible.splice
#print axioms pull_price
end HalfCuts
