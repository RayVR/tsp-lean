import LinkOrder.Join
import LinkCuts.Selections

/-!
# Disjoint requests for an orientation

Each vertex of a quotient can select one even set of incident links
with ends in the same class there. A request requires at most half
of these links to have any particular color.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {A B : Finset V} {v : V} {a b : E} {z : V → Bool}
variable {p : V → E → Bool} {U W : Finset V} {T : V → Finset E}

/-- Requests at the vertices in U suffice for the budget on S.
No request at a vertex of S outside U enters this condition. -/
def CanPay (g : E → V × V) (p : V → E → Bool) (Z : Finset E) (S U : Finset V) : Prop :=
  U ⊆ S ∧ ∃ T : V → Finset E, (∀ v ∈ U, Request g p v (T v)) ∧
    ∀ k : E → Fin 4, (∀ v ∈ U, SplitList k (T v)) → LabelBudget g S k Z

omit [Fintype V] in
theorem CanPay.single (g : E → V × V) (p : V → E → Bool) (Z : Finset E) (v : V) :
    CanPay g p Z {v} ∅ :=
  ⟨empty_subset _,fun _ => ∅,by simp,fun k _ => LabelBudget.single _ _ _ _⟩

omit [Fintype V] in
private theorem CanPay.combine (h₁ : CanPay g p Z A U) (h₂ : CanPay g p Z B W)
    (hd : Disjoint A B) {M : Finset V} (hm : M ⊆ A ∪ B) (hu : Disjoint M (U ∪ W))
    (R : V → Finset E) (hr : ∀ v ∈ M, Request g p v (R v))
    (hj : ∀ k, (∀ v ∈ M, SplitList k (R v)) → JoinCost k (across g (A ∪ B) A) Z) :
    CanPay g p Z (A ∪ B) (M ∪ (U ∪ W)) := by
  obtain ⟨hU,T,hT,ht⟩ := h₁
  obtain ⟨hW,F,hF,hf⟩ := h₂
  let L (u) := if u ∈ M then R u else if u ∈ U then T u else F u
  have hl (u) (hh : u ∈ U) : L u = T u := by
    have hn : u ∉ M := fun h => disjoint_left.mp hu h (mem_union_left _ hh)
    simp [L,hn,hh]
  have hw (u) (hh : u ∈ W) : L u = F u := by
    have hn : u ∉ M := fun h => disjoint_left.mp hu h (mem_union_right _ hh)
    have hx : u ∉ U := fun h => disjoint_left.mp hd (hU h) (hW hh)
    simp [L,hx,hn]
  refine ⟨union_subset hm (union_subset_union hU hW),L,?_,fun k hk => ?_⟩
  · intro u hh
    rcases mem_union.mp hh with h|h
    · simpa [L,h] using hr u h
    rcases mem_union.mp h with h|h
    · rw [hl u h]; exact hT u h
    rw [hw u h]; exact hF u h
  exact LabelBudget.join
    (ht k fun u h => hl u h ▸ hk u (mem_union_right _ (mem_union_left _ h)))
    (hf k fun u h => hw u h ▸ hk u (mem_union_right _ (mem_union_right _ h))) hd
    (hj k fun u h => by simpa [L,h] using hk u (mem_union_left _ h))

omit [Fintype V] in
/-- Six available links pay for every coloring. The two regions
can keep all their requests, including those at the boundary. -/
theorem CanPay.six (h₁ : CanPay g p Z A U) (h₂ : CanPay g p Z B W)
    (hd : Disjoint A B) (hc : 6 ≤ (across g (A ∪ B) A \ Z).card) :
    CanPay g p Z (A ∪ B) (U ∪ W) := by
  simpa only [empty_union] using h₁.combine h₂ hd (empty_subset _) (by simp)
    (fun _ => ∅) (by simp) (fun k _ => JoinCost.six k hc)

omit [Fintype V] in
/-- The request at v gives the two different colors across the join.
Neither input region has already used that request. -/
theorem CanPay.join (h₁ : CanPay g p Z A U) (h₂ : CanPay g p Z B W)
    (hd : Disjoint A B) (hv : v ∈ A ∪ B) (hu : v ∉ U ∪ W)
    (hr : Request g p v {a,b})
    (ha : a ∈ across g (A ∪ B) A) (hb : b ∈ across g (A ∪ B) A)
    (hc : 2 ≤ (across g (A ∪ B) A \ Z).card) :
    CanPay g p Z (A ∪ B) (insert v (U ∪ W)) := by
  rw [show insert v (U ∪ W) = {v} ∪ (U ∪ W) by ext; simp]
  exact h₁.combine h₂ hd (singleton_subset_iff.mpr hv) (disjoint_singleton_left.mpr hu)
    (fun _ => {a,b}) (by simpa using hr)
    fun k hk => JoinCost.pair ha hb (hk v (mem_singleton_self _)).ne hc

#print axioms CanPay.six
#print axioms CanPay.join

end
end RailBridge.SixBlock
