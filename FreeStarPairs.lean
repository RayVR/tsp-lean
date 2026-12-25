import RepairFreedom
import RootIntersection
import LiveRoot
import ThreeMarks

/-!
# Independent local choices with a prescribed repair

Specify two possible comparisons at each nonroot vertex.
Select distinct vertices and one of their two comparisons.
Each assignment at the selected vertices has an even coloring
with the initial root colors and the same repair.
-/

namespace RailBridge.Paired
open Finset Uniform Module Turns
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {x : E → Bool} {H : Finset E}
    {p : V → Fin 4 → E}

omit [DecidableEq E] in
/-- A flow after root deletion is also a flow on the original graph. -/
theorem original_flow (h : rootCycles (rootGraph u g)) : Binary.Flow g h.val := by
  apply flow_stars.mpr
  intro v
  have h' := flow_stars.mp h.property.1 ((Equiv.optionSubtypeNe u).symm v)
  rwa [live_root_star,Equiv.apply_symm_apply] at h'

/-- For one choice of pair at each vertex, the changes on the
selected pairs determine the whole change with zero root bits. -/
private theorem star_tests (hg : Quartic g) (hl : ∀ i, (g i).1 ≠ (g i).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v) (u : V) :
    ∃ j : V → Fin 4, (∀ v, j v = 0 ∨ j v = 1) ∧
      ∀ h ∈ rootCycles (rootGraph u g), (∀ v : Rest u, h (p v.val 2) = h (p v.val (j v.val))) →
        h = 0 := by
  obtain ⟨d,D,hd⟩ := exists_turn_basis hg hl hp u
  let j (v) : Fin 4 := if d v = 0 then 0 else 1
  refine ⟨j,fun v => by unfold j; split <;> simp,?_⟩
  intro h hh ht
  have hf := original_flow (u := u) (g := g) ⟨h,hh⟩
  have hz (i) : h (p u i) = 0 := by
    apply hh.2
    rw [live_root_star]
    exact (hp u).2 ▸ mem_image_of_mem _ (mem_univ i)
  have he (v : V) : Turns.turn p d v h = 0 := by
    by_cases hv : v = u
    · simp [hv,Turns.turn,marks,hz]
    have ha : h (p v 2) = h (p v (j v)) := ht ⟨v,hv⟩
    unfold Turns.turn marks
    rw [ha]
    rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) (d v) with h0|h1
    · simp [j,h0,CharTwo.add_self_eq_zero]
    simp [j,h1,CharTwo.add_self_eq_zero]
  have hm (v) : marks p v h = 0 := by
    rw [hd.read_marks hp hf]
    simp [he]
  exact funext fun i => (flat_constant hg hl (fun v => star_flat hp hf v (he v) (hm v))
    i (p u 0)).trans (hz 0)

/-- The dimension after deletion of the root is one less than
the number of vertices left. -/
theorem root_cycle_rank (hg : Quartic g) (hl : ∀ i, (g i).1 ≠ (g i).2) (o : Rest u) :
    finrank 𝔽 (rootCycles (rootGraph u g)) + 1 = Fintype.card (Rest u) := by
  have hne : ∀ i, (rootGraph u g i).1 ≠ (rootGraph u g i).2 :=
    fun i => (Equiv.optionSubtypeNe u).symm.injective.ne (hl i)
  have h := root_cycle_card (root_quartic u hg) hne o
  rw [Module.card_eq_pow_finrank (K := 𝔽),ZMod.card] at h
  have hh := (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective h
  change finrank 𝔽 (rootCycles (rootGraph u g)) = Fintype.card (Rest u) - 1 at hh
  haveI : Nonempty (Rest u) := ⟨o⟩
  have := Fintype.card_pos (α := Rest u)
  omega

/-- The number of selected vertices is at least the graphic rank
of H after deletion of the root. At each vertex compare port two
with port zero or port one. All assignments keep the root bits. -/
theorem free_star_pairs (hg : Quartic g) (hl : ∀ i, (g i).1 ≠ (g i).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (hx : Parity g x) (hH : ∀ b, Away g u (color x b ∪ H)) (o : Rest u) :
    let G := interior (rootGraph u g) o
    ∃ (j : V → Fin 4) (S : Finset (Rest u)), (∀ v, j v = 0 ∨ j v = 1) ∧
      Fintype.card (Rest u) ≤ (clusters G H univ).parts.card + S.card ∧
      ∀ b : Rest u → Bool, ∃ y : E → Bool, Parity g y ∧ (∀ i ∈ star g u, y i = x i) ∧
        (∀ c, Away g u (color y c ∪ H)) ∧
        ∀ v ∈ S, (y (p v.val 2) ^^ y (p v.val (j v.val))) = b v := by
  intro G
  obtain ⟨j,hj,hs⟩ := star_tests hg hl hp u
  let K := rootCycles (rootGraph u g)
  let L (i : E) : Module.Dual 𝔽 (E → 𝔽) := LinearMap.proj i
  let a (v : Rest u) := L (p v.val 2) - L (p v.val (j v.val))
  obtain ⟨S,hS,_,hb⟩ := free_repair_tests (fun c => (rootGraph_away.mpr (hH c)).interior o)
    o K a (fun h hh ha => hs h hh (fun v => sub_eq_zero.mp (ha v)))
  refine ⟨j,S,hj,?_,fun b => ?_⟩
  · rw [← root_cycle_rank hg hl o]
    exact hS
  let t (v : Rest u) : 𝔽 := (b v ^^ (x (p v.val 2) ^^ x (p v.val (j v.val)))).toNat
  obtain ⟨h,hk,ha,hc⟩ := hb t
  have hpar : Parity g (fun i => decide (h i = 1)) :=
    Binary.flow_parity (original_flow (u := u) (g := g) ⟨h,hk⟩)
  refine ⟨_,hx.xor hpar,?_,fun c => rootGraph_away.mp (away_of_interior (hc c)),?_⟩
  · intro i hi
    have hz : h i = 0 := hk.2 i (by rw [live_root_star]; exact hi)
    simp [hz]
  intro v hv
  have he : ∀ (r s : 𝔽) (a b c : Bool), r - s = ((c ^^ (a ^^ b)).toNat : 𝔽) →
      ((a ^^ decide (r = 1)) ^^ (b ^^ decide (s = 1))) = c := by decide
  exact he _ _ _ _ _ (ha v hv)

#print axioms free_star_pairs
end
end RailBridge.Paired
