import ConnectedParityCut
import CompactExact

/-!
# Simple bipartite graphs suffice for connected parity cuts

The eight-vertex expansion keeps a distinct edge for each external label.
An Euler circuit gives one cycle on all ports. A cover on the new graph
restricts to the original edge labels with no loss of multiplicity.
-/

namespace RailBridge

open Finset CutParityLaw FractionalCuts

variable {V E F : Type} [Fintype E] [Fintype F] {g : E → V × V} {k : ℕ}

/-- Equal totals for every cost give a bijection of the occurrences.
The labels can have repetitions on each side. -/
theorem match_totals {a : E → V} {b : F → V}
    (h : ∀ w : V → ℝ, (∑ e, w (a e)) = ∑ p, w (b p)) :
    ∃ t : E ≃ F, ∀ e, b (t e) = a e := by
  classical
  have hcard (v : V) : Fintype.card {e // a e = v} = Fintype.card {p // b p = v} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [sum_boole,Nat.cast_inj] using h (fun x => if x = v then 1 else 0)
  let e := fun v => Fintype.equivOfCardEq (hcard v)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

/-- An undirected edge table determines the cover test, also for parallel copies. -/
theorem cover_of_sums {d : F → V × V}
    (hs : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      (∑ e, c (g e).1 (g e).2) = ∑ p, c (d p).1 (d p).2)
    (h : SimpleCover d k) : SimpleCover g k := by
  obtain ⟨t,ht⟩ := match_totals (a := fun e => s((g e).1,(g e).2))
    (b := fun p => s((d p).1,(d p).2))
    (fun w => hs (fun u v => w s(u,v)) (fun u v => congrArg w Sym2.eq_swap))
  obtain ⟨f,hf,hb,hc⟩ := h
  refine ⟨fun j e => f j (t e),fun j e => hf j _,fun e => hb _,fun j z hne => ?_⟩
  have heq : crossing g (fun e => f j (t e)) z = crossing d (f j) z := by
    unfold crossing
    rw [← t.sum_comp]
    apply sum_congr rfl
    intro e _
    rcases Sym2.eq_iff.mp (ht e) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp only [h₁,h₂,ne_comm]
  rw [heq]
  exact hc j z hne

omit [Fintype F] in
/-- Contract all internal edges. A cut of the original vertices has
the same selected external edges as its inverse image. -/
theorem SimpleCover.contract {m : ℕ} {t : E → Fin m × Fin m}
    {W D : V → Type} [Fintype V] [∀ v, Fintype (D v)] [∀ v, Nonempty (W v)]
    {d : ∀ v, D v → W v × W v} {a : ∀ v, Fin m → W v}
    (h : SimpleCover (Join.expansion g t W D d a) k) : SimpleCover g k := by
  obtain ⟨f,hf,hb,hc⟩ := h
  refine ⟨fun j e => f j (.inl e),fun j e => hf j _,fun e => hb _,fun j z hz => ?_⟩
  obtain ⟨u,v,hne⟩ := hz
  have h' := hc j (fun w => z w.1)
    ⟨⟨u,Classical.arbitrary _⟩,⟨v,Classical.arbitrary _⟩,hne⟩
  simpa only [crossing,Fintype.sum_sum_type,Join.expansion,Join.external,ne_eq,
    not_true_eq_false,if_false,sum_const_zero,add_zero] using h'

namespace Paired

open Join

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- One simple bipartite instance covers all multipliers. -/
theorem Quartic.single_cover (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : Equiv.Perm (W × Bool)),
      Fintype.card W = 8 * Fintype.card V ∧
      (∀ p, p.1 ≠ (A p).1) ∧ Function.Injective (fun p => s(p.1,(A p).1)) ∧
      (∃ z : W → Bool, ∀ p, z p.1 ≠ z (A p).1) ∧
      (∀ z : W × Bool → Bool, (∀ p, z p = z (A p)) → ∀ p q, z p = z q) ∧
      (∀ z : W → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p : W × Bool => z p.1 ≠ z (A p).1).card) ∧
      ∀ k, SimpleCover (fun p => (p.1,(A p).1)) k → SimpleCover g k := by
  obtain ⟨R,hR,h4,hback⟩ := hg.rotation_cover hl
  obtain ⟨t,_,_,hy,hu,hz⟩ := compact_rotation R hR h4
  let d := fun e : V × Bool => (e.1,(R e).1)
  let W := Σ _ : V, CompactVertex
  letI : Nonempty W := ⟨⟨Classical.arbitrary V,compactPort 0⟩⟩
  let G := expansion d t (fun _ => CompactVertex) (fun _ => Fin 14)
    (fun _ => compactEdge) (fun _ => compactPort)
  let y := graphPoint 4 G
  have hd (i j : W) : ∃ l : ℕ, (2 : ℝ) * y i j = l := by
    rcases (show y i j = 0 ∨ y i j = 1 / 2 from hu i j) with h|h
    · exact ⟨0,by norm_num [h]⟩
    exact ⟨1,by norm_num [h]⟩
  obtain ⟨A,hA,hs,hv⟩ := half_support_single_rotation hy hd
  obtain ⟨hc,hi,ha⟩ := rotation_support hy hu (fun i => i.2.2) hz A hA hv
  refine ⟨W,inferInstance,inferInstance,A,?_,hA,hi,⟨fun i => i.2.2,ha⟩,hs,hc,
    fun k h => hback k ?_⟩
  · simp [W,CompactVertex,Fintype.card_sigma,mul_comm]
  suffices SimpleCover G k from this.contract
  apply cover_of_sums _ h
  intro c hsym
  have ho := hv c hsym
  rw [graphPoint_cost _ _ _ hsym] at ho
  norm_num only [Nat.cast_ofNat] at ho
  linarith

#print axioms Quartic.single_cover

end Paired
end RailBridge
