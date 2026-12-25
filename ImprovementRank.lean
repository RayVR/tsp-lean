import RepairFreedom
import RecolorPrice
import LevelBalance

/-!
# Linear spaces of changes with a lower charge

A single cut detects all nonzero changes of the space. The cut
cannot cross the repair or a free edge. The dimension of the
space plus the row deficit is at most the rank of the paid edges
after contraction of the free edges.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E I : Type} [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype E]
    [DecidableEq E] [Fintype I] {G : E → W × W} {H : Finset E} {x : E → Bool}
    {K : Submodule 𝔽 (E → 𝔽)}

/-- If no nonzero change keeps the repair, one label detects each
change. The intersection of a change and its cut cannot be a cut. -/
theorem isolated_repair (hx : ∀ b, Connected G (color x b ∪ H)) (o : W)
    (hi : ∀ h ∈ K, (∀ c, Connected G (color (fun i => x i ^^ decide (h i = 1)) c ∪ H)) →
      h = 0) :
    finrank 𝔽 K + 1 ≤ (clusters G H univ).parts.card ∧
    ∃ p : W → 𝔽, p o = 0 ∧ (∀ i ∈ H, Binary.diff G p i = 0) ∧
      ∀ h ∈ K, (∃ z, ∀ j, h j * Binary.diff G p j = Binary.diff G z j) → h = 0 := by
  obtain ⟨S,hs,⟨p,hp,hpH,ht⟩,ha⟩ := free_repair_tests hx o K
    (fun i => LinearMap.proj i) (fun h _ he => funext he)
  obtain ⟨h,hk,hh,hc⟩ := ha (fun _ => 1)
  have he : S = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨i,hi'⟩ => by
    have h1 : h i = 1 := hh i hi'
    rw [hi h hk hc] at h1
    exact zero_ne_one h1
  rw [he,card_empty,add_zero] at hs
  exact ⟨hs,p,hp,hpH,fun h hk => ht h hk (by simp [he])⟩

variable [Nonempty W] {g : E → V × V} {r : Fin 4 → E} {s : Fin 4} {u : V}
    {w : E → ℝ} {c : (E → Bool) → ℝ} {ρ : ℝ}
    {q : I → ℝ} {y : I → E → Bool} {F : I → Finset E}

/-- Permit purchase of T to span all free edges. If each nonzero
change saves more than this cost in charges, the same label detects
all these changes. This applies to each choice of the paid set P. -/
theorem BalancedTest.improvement_rank (h : BalancedTest g u r s w c ρ q y F)
    (hall : Connected G univ) (hg : ∀ U, Connected G U ↔ Away g u U)
    {i : I} (hi : 0 < q i) (o : W) (P T : Finset E) (ht : Spans G (F i ∪ T) Pᶜ)
    (hk : ∀ a ∈ K, a ≠ 0 →
      let z e := y i e ^^ decide (a e = 1)
      Parity g z ∧ cutState (z ∘ r) = cutState (y i ∘ r) ∧
        c z + 6 * (∑ e ∈ T \ F i, w e) < c (y i)) :
    finrank 𝔽 K + (∑ b, repairRank G (color (y i) b) P) ≤ repairRank G ∅ P ∧
    ∃ p : W → 𝔽, p o = 0 ∧ (∀ j ∈ F i ∪ Pᶜ, Binary.diff G p j = 0) ∧
      ∀ a ∈ K, (∃ z, ∀ j, a j * Binary.diff G p j = Binary.diff G z j) → a = 0 := by
  have hf (b) := (hg _).mpr (h.away i b)
  have hc (b) : Connected G (color (y i) b ∪ (F i ∪ Pᶜ)) :=
    connected_mono (hf b) (union_subset_union Subset.rfl subset_union_left)
  obtain ⟨k,hs,hmin⟩ := h.optimal i hi
  suffices hi' : ∀ a ∈ K,
      (∀ b, Connected G (color (fun e => y i e ^^ decide (a e = 1)) b ∪ (F i ∪ Pᶜ))) →
      a = 0 by
    obtain ⟨hh,hp⟩ := isolated_repair hc o hi'
    have hu := repair_contraction hall hf P
    exact ⟨by omega,hp⟩
  intro a ha hconn
  refine Classical.byContradiction fun hn => ?_
  let z e := y i e ^^ decide (a e = 1)
  obtain ⟨hz,hr,hprice⟩ := hk a ha hn
  have hnew (b) : Connected G (color z b ∪ (F i ∪ T)) := by
    intro p hp
    apply hconn b p
    intro e he
    rcases mem_union.mp he with he|he
    · exact hp _ (mem_union_left _ he)
    rcases mem_union.mp he with he|he
    · exact hp _ (mem_union_right _ (mem_union_left _ he))
    exact ht p (fun j hj => hp j (mem_union_right _ hj)) e he
  have hu := hmin z (F i ∪ T) hz (fun b => (hg _).mp (hnew b)) (by rw [hr]; exact hs)
  rw [show F i ∪ T = F i ∪ (T \ F i) by ext; simp,sum_union disjoint_sdiff_self_right] at hu
  change c z + _ < _ at hprice
  linarith only [hu,hprice]

#print axioms BalancedTest.improvement_rank
end
end RailBridge.Paired
