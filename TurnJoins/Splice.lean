import TurnJoins.Paint

/-!
# Four-edge joins with prescribed counts of changes

The input lists can have different lengths.
At each surviving vertex the new list keeps the frequencies of
all three splits from that side.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {S : Finset V} {J : Type} [Fintype J] {x z : J → E → Bool} {m : ℕ}

omit [Fintype V] in
private theorem local_turns (hx : TurnList (sideGraph g S) X m x) (w : S)
    (hz : ∀ i, ∀ d ∈ star g w.val, z i d = x i d) :
    (∀ i, Even (∑ d ∈ star g w.val, (z i d).toNat)) ∧
    ∀ a ∈ star g w.val, ∀ b ∈ star g w.val, a ≠ b →
      ∑ i, jump (z i a) (z i b) = (680 + 120 * jump (decide (a ∈ X)) (decide (b ∈ X))) * m := by
  constructor
  · intro i
    have he := hx.even i (some w)
    rw [side_star] at he
    rwa [sum_congr rfl fun d hd => congrArg Bool.toNat (hz i d hd)]
  intro a ha b hb hne
  have hc := hx.counts (some w)
  rw [side_star] at hc
  simp_rw [fun i => hz i a ha,fun i => hz i b hb]
  exact hc _ ha _ hb hne

/-- Insert an open shore. The reference edge set must give the
same split on each copy of the cut. Internal and external capacities
stay unchanged. -/
theorem FitsTurns.splice (hg : Quartic g) (ha : Quartic (sideGraph g S))
    (hb : Quartic (sideGraph g Sᶜ)) (r : S)
    (hl : FitsTurns (sideGraph g S) X (interior (sideGraph g S) r))
    (hr : FitsTurns (sideGraph g Sᶜ) X (sideGraph g Sᶜ)) :
    FitsTurns g X g := by
  obtain ⟨J,_,m,x,y,hx,hy,h₁,h₂,he⟩ := hl.align ha (other_root g S).symm r hr
  let z := paint g S x y
  have hc (u : V) : (∀ i, Even (∑ d ∈ star g u, (z i d).toNat)) ∧
      ∀ a ∈ star g u, ∀ b ∈ star g u, a ≠ b →
        ∑ i, jump (z i a) (z i b) = (680 + 120 * jump (decide (a ∈ X)) (decide (b ∈ X))) * m := by
    by_cases hu : u ∈ S
    · exact local_turns hx ⟨u,hu⟩ (fun i => paint_left he i ⟨u,hu⟩)
    exact local_turns hy ⟨u,mem_compl.mpr hu⟩
      (fun i => paint_right (X := x) (Y := y) i ⟨u,mem_compl.mpr hu⟩)
  exact ⟨J,inferInstance,m,z,⟨hx.pos,hx.size,fun j v => (hc v).1 j,fun v => (hc v).2⟩,
    paint_budget hg ha hb r h₁ h₂⟩

#print axioms FitsTurns.splice

end
end RailBridge.FactorSwap
