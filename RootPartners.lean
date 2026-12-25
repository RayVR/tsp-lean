import SubspacePartner
import FreeStarPairs

/-!
# Changes that keep the root bits and the repair

Each repaired coloring gives all the required boundary functionals
on the full space of changes. Thus a proper subspace of dimension
at most the rank of the repair cannot contain all successful changes.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : E → V × V} {x : E → Bool} {H : Finset E} {u : V}

/-- The flow that reads a given label can omit each root edge.
These edges are loops after root deletion. -/
theorem root_reads {J : E → Option V × Option V} (o : V)
    (hx : ∀ b, Connected (interior J o) (color x b ∪ H)) :
    ∀ p : V → 𝔽, p o = 0 → (∀ e ∈ H, Binary.diff (interior J o) p e = 0) →
      (∀ h ∈ rootCycles J,
        (∑ e, h e * (x e).toNat * Binary.diff (interior J o) p e) = 0) → p = 0 := by
  obtain ⟨D,hd,he⟩ := repair_flow_rows hx o
  have hz (e) (h : e ∈ star J none) (p : V → 𝔽) : Binary.diff (interior J o) p e = 0 := by
    rcases hf : J e with ⟨_|v,_|w⟩ <;> simp [star,hf,interior,Binary.diff] at h ⊢
  intro p hp hh h
  funext v
  let d (e) := if e ∈ star J none then 0 else D v e
  have h0 (e) (he : e ∈ star J none) : d e = 0 := if_pos he
  have hk : d ∈ rootCycles J := by
    refine ⟨(interior_flow o d h0).mp (fun q => ?_),h0⟩
    refine Eq.trans (sum_congr rfl ?_) (hd v q)
    intro e _
    by_cases hf : e ∈ star J none
    · simp [hz _ hf]
    simp [d,hf]
  refine (he v p hp hh).symm.trans ((sum_congr rfl ?_).trans (h d hk))
  intro e _
  by_cases hf : e ∈ star J none
  · simp [hz _ hf]
  cases hx : x e <;> simp [d,hf]

/-- On a loopless quartic graph, even a specified subspace of
dimension equal to the rank of the repair can be avoided if proper. -/
theorem root_outside (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Parity g x) (hh : ∀ b, Away g u (color x b ∪ H)) (o : Rest u)
    (N : Submodule 𝔽 (rootCycles (rootGraph u g))) (hn : N ≠ ⊤)
    (hd : finrank 𝔽 N + (clusters (interior (rootGraph u g) o) H univ).parts.card ≤
      Fintype.card (Rest u)) :
    ∃ h : rootCycles (rootGraph u g), h ∉ N ∧
      let y e := x e ^^ decide (h.val e = 1)
      Parity g y ∧ (∀ i ∈ star g u, y i = x i) ∧ ∀ b, Away g u (color y b ∪ H) := by
  rw [← root_cycle_rank hg hl o] at hd
  have hf (b) := (rootGraph_away.mpr (hh b)).interior o
  obtain ⟨h,hn',ht⟩ := repair_outside
    (fun h (hh : h ∈ rootCycles (rootGraph u g)) => (interior_flow o h hh.2).mpr hh.1)
    o (fun e => (x e).toNat) N hn hd (root_reads o hf)
  refine ⟨h,hn',hx.xor (Binary.flow_parity (original_flow h)),?_,?_⟩
  · intro i hi
    have hz := h.property.2 i (by rw [live_root_star]; exact hi)
    simp [hz]
  intro b
  rw [xor_binary_change]
  exact rootGraph_away.mp (away_of_interior (ht b))

#print axioms root_outside
end
end RailBridge.Paired
