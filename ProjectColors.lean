import FlowBoundary
import MarkedRows

/-!
# Contraction of complementary color laws

A projection preserves the external edge counts if it preserves the cost
for each symmetric table with zero diagonal. Internal edges disappear.
The projected colors keep parity and each of the two partition estimates.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E B Ω : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype E] [Fintype B] [Fintype Ω] {g : E → W × W} {d : B → V × V}
    {π : W → V} {p : Ω → ℝ} {x : Ω → E → Bool}

omit [Fintype W] [DecidableEq W] [Fintype V] in
/-- A bijection pairs the edges of the smaller graph with all external edges. -/
theorem external_edges
    (hd : ∀ a, (d a).1 ≠ (d a).2)
    (hc : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ v, c v v = 0) →
      ∑ e, c (π (g e).1) (π (g e).2) = ∑ a, c (d a).1 (d a).2) :
    ∃ j : B → E, Function.Injective j ∧
      (∀ a, s(π (g (j a)).1, π (g (j a)).2) = s((d a).1, (d a).2)) ∧
      ∀ e, π (g e).1 = π (g e).2 ∨ ∃ a, j a = e := by
  classical
  let l (a : B) := s((d a).1, (d a).2)
  let T := {e // π (g e).1 ≠ π (g e).2}
  let r (e : T) := s(π (g e.1).1, π (g e.1).2)
  have hf (z : Sym2 V) : Fintype.card {a // l a = z} = Fintype.card {e // r e = z} := by
    let c : V → V → ℝ := fun u v => if u ≠ v ∧ s(u,v) = z then 1 else 0
    have h := hc c (by intro u v; simp only [c, Sym2.eq_swap, ne_comm])
      (fun u => by simp [c])
    have hr : (∑ e : T, if r e = z then (1:ℝ) else 0) =
        ∑ e, c (π (g e).1) (π (g e).2) := by
      let S := univ.filter fun e => π (g e).1 ≠ π (g e).2
      rw [← sum_subtype (p := fun e => π (g e).1 ≠ π (g e).2) S (by simp [S])
        (fun e => if s(π (g e).1,π (g e).2) = z then (1:ℝ) else 0)]
      simp only [S,sum_filter,c]
      refine sum_congr rfl fun e _ => ?_
      split <;> simp [*]
    rw [← hr] at h
    have hl (a) : c (d a).1 (d a).2 = if l a = z then 1 else 0 := by simp [c,l,hd a]
    simp_rw [hl] at h
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj] using h.symm
  let F (z) := Fintype.equivOfCardEq (hf z)
  let j : B ≃ T := Equiv.ofFiberEquiv F
  refine ⟨fun a => (j a).1,Subtype.val_injective.comp j.injective,?_,?_⟩
  · exact Equiv.ofFiberEquiv_map F
  intro e
  refine or_iff_not_imp_left.mpr fun he => ?_
  obtain ⟨a,ha⟩ := j.surjective ⟨e,he⟩
  exact ⟨a,congrArg Subtype.val ha⟩

theorem Parity.binary {y : E → Bool} (hx : Parity g y) :
    Binary.Flow g (fun e => ((y e).toNat : ZMod 2)) := by
  intro f
  rw [← Binary.star_boundary]
  apply sum_eq_zero
  intro v _
  have h : (∑ e ∈ star g v, ((y e).toNat : ZMod 2)) = 0 := by
    simpa only [Nat.cast_sum] using ZMod.eq_zero_iff_even.mpr (hx v)
  rw [h,zero_mul]

variable {j : B → E}
    (hj : Function.Injective j)
    (he : ∀ a, s(π (g (j a)).1, π (g (j a)).2) = s((d a).1, (d a).2))
    (hall : ∀ e, π (g e).1 = π (g e).2 ∨ ∃ a, j a = e)

include hj he hall in
theorem Parity.project {y : E → Bool} (hx : Parity g y) :
    Parity d (y ∘ j) := by
  classical
  let q (e) := ((y e).toNat : ZMod 2)
  have hq : Binary.Flow g q := hx.binary
  have ht : Binary.Flow d (q ∘ j) := by
    intro f
    have hz := hq (f ∘ π)
    calc
      _ = ∑ e ∈ univ.image j, q e * Binary.diff g (f ∘ π) e := by
        rw [sum_image hj.injOn]
        refine sum_congr rfl fun a _ => ?_
        rcases Sym2.eq_iff.mp (he a) with ⟨h,k⟩|⟨h,k⟩ <;>
          simp [Binary.diff,h,k,CharTwo.sub_eq_add,add_comm]
      _ = _ := Eq.trans (sum_subset (subset_univ _) (by
        intro e _ hn
        rcases hall e with h|⟨a,rfl⟩
        · simp [Binary.diff,h]
        exact (hn (mem_image_of_mem j (mem_univ a))).elim)) hz
  have hb : (fun a => decide ((q ∘ j) a = 1)) = y ∘ j := by
    funext a
    simp only [Function.comp_apply,q]
    exact (show ∀ b : Bool, decide ((b.toNat : ZMod 2) = 1) = b by decide) (y (j a))
  rw [← hb]
  exact Binary.flow_parity ht

include he hall in
omit [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V] [Fintype B] [Fintype E] in
private theorem edge_labels {α : Type} {f : V → α} {e : E}
    (hf : ∀ a, j a = e → f (d a).1 = f (d a).2) :
    f (π (g e).1) = f (π (g e).2) := by
  rcases hall e with h|⟨a,rfl⟩
  · rw [h]
  rcases Sym2.eq_iff.mp (he a) with ⟨h,k⟩|⟨h,k⟩
  · rw [h,k,hf a rfl]
  rw [h,k,hf a rfl]

include he hall in
omit [DecidableEq W] in
theorem ColorRank.project (hπ : Function.Surjective π) (h : ColorRank g p x) :
    ColorRank d p (fun i => x i ∘ j) := by
  intro α _ m f hc hf
  have hp := h (m ∘ π) (fun i => f i ∘ π) (by
    intro i e ha
    apply edge_labels he hall
    rintro a rfl
    exact hc i a (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩))
    (fun i u v huv => hf i _ _ huv)
  simpa only [← image_image,image_univ_of_surjective hπ] using hp


include hj he hall in
/-- Each external edge keeps its own repair allowance. -/
theorem project_partitions [DecidableEq E] [DecidableEq B]
    (hπ : Function.Surjective π) {b : E → ℝ}
    (h : PartitionBounds (fun _ => g) (fun a : Ω × Bool => color (x a.1) a.2)
      (fun a => p a.1) b) :
    PartitionBounds (fun _ => d) (fun a : Ω × Bool => color (x a.1 ∘ j) a.2)
      (fun a => p a.1) (b ∘ j) := by
  intro P f hf
  obtain ⟨σ,hσ⟩ := hπ.hasRightInverse
  have hi := hσ.injective
  let F (a : Ω × Bool) := σ ∘ f a ∘ π
  have hcard (a : Ω × Bool) : (univ.image (F a)).card = (univ.image (f a)).card := by
    simp only [F,← image_image,image_univ_of_surjective hπ,card_image_of_injective _ hi]
  have ha := h (P.image j) F (by
    intro i e he'
    refine congrArg σ ?_
    apply edge_labels he hall
    rintro a rfl
    apply hf i a
    rcases he' with hk|hk
    · exact Or.inl (mem_filter.mpr ⟨mem_univ a,(mem_filter.mp hk).2⟩)
    exact Or.inr fun hm => hk (mem_image_of_mem j hm))
  simp_rw [hcard] at ha
  rwa [sum_image hj.injOn] at ha

#print axioms external_edges
#print axioms Parity.project
#print axioms ColorRank.project
#print axioms project_partitions

end
end RailBridge.Paired
