import BranchRows.SixGraph
import TripleLines.Expanders
import SpareCover
import CycleMidpoint.Blocks

/-!
# A network with six ports per block

The quotient has one vertex per block. Each end of a link uses one port.
All blocks have the same list of internal edges. The assignment of links
to ports is arbitrary.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E W F : Type} [Fintype B] [Fintype E] [Fintype W] [Fintype F]
    {a : B × Hub ≃ E × Bool} {d : F → W × W} {t : Hub → W}

abbrev NetEdge (B F E : Type) := B × F ⊕ E

def attach (t : Hub → W) (v : B × Hub) := (v.1,t v.2)

def assembly (a : B × Hub ≃ E × Bool) (d : F → W × W) (t : Hub → W) :
    NetEdge B F E → (B × W) × (B × W)
  | .inl (i,e) => ((i,(d e).1),(i,(d e).2))
  | .inr e => (attach t (a.symm (e,false)), attach t (a.symm (e,true)))

def atPorts (a : B × Hub ≃ E × Bool) (x : E → Bool) (i : B) (w : Hub) :=
  x (a (i,w)).1

def paint (x : E → Bool) (y : B → F → Bool) : NetEdge B F E → Bool :=
  Sum.elim (fun v => y v.1 v.2) x

omit [Fintype W] [Fintype F] in
theorem ends_sum {A : Type} [AddCommMonoid A] (a : B × Hub ≃ E × Bool) (f : B × Hub → A) :
    (∑ e, (f (a.symm (e,false)) + f (a.symm (e,true)))) = ∑ i, ∑ w, f (i,w) := by
  have h := Equiv.sum_comp a.symm f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_bool,add_comm] using h

omit [Fintype W] in
theorem local_sum {A : Type} [AddCommMonoid A] (a : B × Hub ≃ E × Bool)
    (d : F → W × W) (t : Hub → W) (x : E → Bool) (y : B → F → Bool) (b : Bool)
    (f : B × W → A) :
    (∑ e ∈ color (paint x y) b,
      (f (assembly a d t e).1 + f (assembly a d t e).2)) =
    ∑ i, ((∑ e ∈ color (y i) b, (f (i,(d e).1) + f (i,(d e).2))) +
      ∑ w ∈ color (atPorts a x i) b, f (i,t w)) := by
  conv_rhs => rw [sum_add_distrib]
  simp only [color,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,paint,assembly,
    Sum.elim_inl,Sum.elim_inr]
  congr 1
  have h := ends_sum a (fun v => if x (a v).1 = b then f (attach t v) else 0)
  simp only [Fintype.sum_prod_type,Equiv.apply_symm_apply] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun e _ => ?_
  by_cases h : x e = b <;> simp [h]

omit [Fintype W] [Fintype F] in
theorem quotient_even (a : B × Hub ≃ E × Bool) : EvenState (baseSix a) univ := by
  intro f
  rw [show (∑ e, (f (baseSix a e).1 + f (baseSix a e).2)) =
    ∑ i, ∑ _ : Hub, f i from ends_sum a (fun v => f v.1)]
  simp [Hub,show (6 : ZMod 2) = 0 by decide]

#print axioms local_sum
#print axioms quotient_even

variable [DecidableEq B] [DecidableEq E]

omit [Fintype B] [Fintype W] [Fintype F] in
theorem port_card (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (x : E → Bool) (i : B) (b : Bool) :
    (color (atPorts a x i) b).card = (color x b ∩ star (baseSix a) i).card := by
  rw [← baseSix_star hd,color,color,filter_inter,univ_inter,card_filter,card_filter,
    sum_image (hd i).injOn]
  rfl

omit [Fintype W] [Fintype F] in
theorem link_pair [Nontrivial B] (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    ∃ x : E → Bool, (∀ b, Connected (baseSix a) (color x b)) ∧
      ∀ i, ∃ b, (color (atPorts a x i) b).card = 2 := by
  have hall : Connected (baseSix a) univ :=
    connected_of_four_cuts (fun f hf => le_trans (by decide) (hc f hf))
  obtain ⟨W,hw,hu⟩ := spare_rank hall (fun _ => 0) (by simp) (by
    intro U hU hne
    obtain ⟨u,hu⟩ := hU
    obtain ⟨v,hv⟩ : ∃ v, v ∉ U := by
      by_contra! h
      exact hne (eq_univ_of_forall h)
    rw [sum_const_zero,add_zero,card_border_boundary]
    exact hc _ ⟨u,v,by simp [hu,hv]⟩)
  obtain ⟨X,hX,he,hY,he'⟩ := spare_parity (quotient_even _) W hw hu
  let x e := decide (e ∈ X)
  have hp (b) : Connected (baseSix a) (color x b) ∧ EvenState (baseSix a) (color x b) := by
    cases b
    · rw [show color x false = Xᶜ by ext; simp [color,x]]
      exact ⟨hY,he'⟩
    rw [show color x true = X by ext; simp [color,x]]
    exact ⟨hX,he⟩
  refine ⟨x,fun b => (hp b).1,fun i => ?_⟩
  have h (b) : Even (color (atPorts a x i) b).card ∧
      0 < (color (atPorts a x i) b).card := by
    rw [port_card hd]
    refine ⟨CycleMidpoint.degree_even (hp b).2 i,?_⟩
    obtain ⟨j,hj⟩ := exists_ne i
    apply Classical.byContradiction
    intro hn
    have hflat (e) (he : e ∈ color x b) :
        decide ((baseSix a e).1 = i) = decide ((baseSix a e).2 = i) := by
      apply Classical.byContradiction
      intro hf
      have hmem : e ∈ star (baseSix a) i := mem_filter.mpr ⟨mem_univ e,hf⟩
      exact hn (card_pos.mpr ⟨e,mem_inter.mpr ⟨he,hmem⟩⟩)
    have heq := (hp b).1 (fun t => decide (t = i)) hflat j i
    simp [hj] at heq
  have hs : (color (atPorts a x i) true).card + (color (atPorts a x i) false).card = 6 := by
    simpa [color,Hub] using filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun j => atPorts a x i j = true)
  obtain ⟨⟨n,hn⟩,h₁⟩ := h true
  obtain ⟨⟨m,hm⟩,h₂⟩ := h false
  by_cases h0 : (color (atPorts a x i) true).card = 2
  · exact ⟨true,h0⟩
  exact ⟨false,by omega⟩

#print axioms link_pair

end
end RailBridge.SixBlock
