import SparseCuts.Pivot
import StableTrees.Select

/-!
# A spanning set from a bound on the number of blocked edges

Count each edge of a set and all edges that some subset of it can block.
The number of blocked edges also bounds the cost of a link in the chain argument.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section


open StableTrees
variable {E : Type} [Fintype E] [DecidableEq E]

variable {P : Finset E → Prop} {k : ℕ}

private theorem size_side (U : Finset (E × Bool)) :
    (takeSide true U).card ≤ U.card := by
  apply card_le_card_of_injOn (fun e => (e,true))
  · intro e he
    exact mem_take.mp he
  exact fun _ _ _ _ h => congrArg Prod.fst h

private theorem side_down (hp : ClosedDown P) : ClosedDown (fun S => P (takeSide true S)) :=
  fun _ _ hs h => hp _ _ (fun _ hx => mem_take.mpr (hs (mem_take.mp hx))) h

private theorem side_blocks {D : Finset (E × Bool)} {e : E}
    (h : Blocks (fun S => P (takeSide true S)) D (e,true)) :
    Blocks P (takeSide true D) e := by
  rcases h with h|⟨F,hf,hp,hn⟩
  · exact .inl (mem_take.mpr h)
  exact .inr ⟨takeSide true F,fun _ hx => mem_take.mpr (hf (mem_take.mp hx)),
    hp,by simpa only [take_insert] using hn⟩

/-- The bound uses all obstructions, including sets of three or more edges. -/
theorem enough (hp : ClosedDown P) (T : Finset E)
    (h : ∀ D : Finset E, D.card + 2 ≤ 2*k → ∃ e ∈ T, ¬ Blocks P D e) :
    Depth P T k := by
  let U := T.image fun e => (e,true)
  apply fill_of_free (side_down hp) _ (D := ∅) (T := U)
  · intro S hs e he hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rw [take_insert,take_false]
    refine ⟨?_,insert_subset hx hs.2.1,hs.2.2⟩
    exact by_contra fun hn => hb (.inr ⟨S,subset_union_right,hs.1,by simpa only [take_insert] using hn⟩)
  · intro D hd
    obtain ⟨e,het,he⟩ := h (takeSide true D) (by have := size_side D; omega)
    rw [empty_union]
    exact ⟨(e,true),mem_image.mpr ⟨e,het,rfl⟩,fun hc => he (side_blocks hc)⟩
  intro S W hs hw
  have ht (b : Bool) : takeSide b S ⊆ takeSide b W :=
    fun _ hx => mem_take.mpr (hs (mem_take.mp hx))
  exact ⟨hp _ _ (ht true) hw.1,(ht true).trans hw.2.1,(ht false).trans hw.2.2⟩

open Uniform

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {g : E → V × V} {A : Finset E}

/-- The width condition applies only to cuts with no edge of the initial graph. -/
theorem select (hall : Connected g univ)
    (hp : ClosedDown P) (hz : P ∅) (hk : 0 < k)
    (hb : ∀ T D : Finset E, (∀ a ∈ T, Blocks P D a) → T.card ≤ k * D.card)
    (hw : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 4 * k ≤ (border g U).card) :
    ∃ S ⊆ Aᶜ, P S ∧ Connected g (A ∪ S) := by
  have h0 : repairRank g A ∅ = 0 :=
    (repairRank_eq_zero_iff hall _ _).mpr (connected_mono hall (by simp))
  have hd (T : Finset E) : Depth P T (repairRank g A T) := by
    apply enough hp
    intro D hD
    by_contra! hn
    have h := hb T D hn
    have h' := width_rank (A := A) (K := 2*k) hall (by
      simpa only [show 2*(2*k) = 4*k by omega] using hw) T
    have := Nat.mul_lt_mul_of_pos_left (show D.card < 2 * repairRank g A T by omega) hk
    rw [← mul_assoc,mul_comm k 2,mul_comm (2*k)] at this
    omega
  obtain ⟨S,hs,hS⟩ := meet (r := repairRank g A) (P := P)
    (fun _ _ ht => repairRank_mono hall A ht) (repairRank_supermodular hall A) h0 hz hd
  refine ⟨S \ A,fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,hp _ _ sdiff_subset hs,?_⟩
  rw [union_sdiff_self_eq_union]
  simpa using (repairRank_eq_zero_iff hall _ _).mp hS

#print axioms select

end
end RailBridge.SparseCuts
