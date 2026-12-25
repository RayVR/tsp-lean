import MarkedSplitCover
import SimpleSplit
import CoreWalkBudget
import QuarticOrientation
import OpenShore

/-!
# Connected parity cuts and the split quotas

At parameter one third the connected parity-cut condition of Kurz
requires a connected even edge subset with marginal at most two thirds
on each edge. The law may have real probabilities.
-/

namespace RailBridge

open Finset CutParityLaw

variable {V E : Type} [Fintype E] {g : E → V × V} {k : ℕ}

/-- A distribution on connected spanning even subsets of the labelled edges.
A proper cut has a positive even number of selected edges in each row. -/
def ConnectedParityCut (g : E → V × V) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (f : J → E → ℕ),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
    (∀ j e, f j e ≤ 1) ∧
    (∀ e, (∑ j, p j * f j e) ≤ 2 / 3) ∧
    ∀ j z, PathSubtour.Nonconstant z →
      2 ≤ crossing g (f j) z ∧ Even (crossing g (f j) z)

/-- The same cut test with a specified number of rows of equal weight. -/
def SimpleCover (g : E → V × V) (k : ℕ) : Prop :=
  ∃ f : Fin (3*k) → E → ℕ, (∀ j e, f j e ≤ 1) ∧ (∀ e, (∑ j, f j e) ≤ 2*k) ∧
    ∀ j z, PathSubtour.Nonconstant z →
      2 ≤ crossing g (f j) z ∧ Even (crossing g (f j) z)

/-- Equal weights suffice even when the hypothesis permits irrational weights. -/
theorem connected_parity_cut_iff :
    ConnectedParityCut g ↔ ∃ k, 0 < k ∧ SimpleCover g k := by
  classical
  constructor
  · rintro ⟨J,_,p,f,hp,ht,hf,hb,hc⟩
    obtain ⟨k,hk,s,hs⟩ := Paired.quota_list 3 (by decide) f (fun _ => 2) p hp ht
      (by simpa using hb)
    exact ⟨k,hk,fun j => f (s j),fun j => hf _,fun e => by simpa [mul_comm] using hs e,
      fun j => hc _⟩
  rintro ⟨k,hk,f,hf,hb,hc⟩
  have h : 0 < (3*k : ℝ) := by positivity
  refine ⟨Fin (3*k),inferInstance,fun _ => (3*k : ℝ)⁻¹,f,fun _ => by positivity,
    ?_,hf,fun e => ?_,hc⟩
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
      mul_inv_cancel₀ h.ne']
  rw [← mul_sum,inv_mul_le_iff₀ h]
  have he : (∑ j, (f j e : ℝ)) ≤ 2*k := by exact_mod_cast hb e
  linarith

namespace Subdivision

open LineCore

variable [Fintype V] [DecidableEq V] {R : Equiv.Perm (V × Bool)}

/-- On the contracted graph, forget the port quotas. -/
theorem LineCore.SimpleSplit.cover (hR : ∀ p, p.1 ≠ (R p).1)
    {f : Fin (3*k) → V × Bool → ℕ} (h : SimpleSplit R f) :
    SimpleCover (fun p => (p.1,(R p).1)) k := by
  obtain ⟨he,_,hc,hf,hb⟩ := h
  refine ⟨f,hf,hb,fun j => ?_⟩
  apply (even_load_iff _ hR (f j)).mpr
  exact ⟨fun i => by rw [rotation_degree hR]; exact he j i,hc j⟩

end Subdivision

namespace Paired

open Subdivision Subdivision.LineCore

variable [Fintype V] [DecidableEq V]

/-- A loopless quartic multigraph has a rotation on the same edge labels.
The change of labels preserves the number of rows in a simple cover. -/
theorem Quartic.rotation_cover (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∃ R : Equiv.Perm (V × Bool), (∀ p, p.1 ≠ (R p).1) ∧
    (∀ z : V → Bool, PathSubtour.Nonconstant z →
      4 ≤ (univ.filter fun p : V × Bool => z p.1 ≠ z (R p).1).card) ∧
    ∀ k, SimpleCover (fun p => (p.1,(R p).1)) k → SimpleCover g k := by
  classical
  obtain ⟨t,h,he,_⟩ := assign_ends hg hl
  let R := t.trans h.symm
  have hor (p) : g (t p) = (p.1,(R p).1) ∨ g (t p) = ((R p).1,p.1) := by
    simpa [R] using he (t p)
  have hc (z : V → Bool) (f : E → ℕ) :
      crossing g f z = crossing (fun p => (p.1,(R p).1)) (fun p => f (t p)) z := by
    unfold crossing
    rw [← t.sum_comp]
    apply sum_congr rfl
    intro p _
    rcases hor p with hp|hp
    · rw [hp]
    simp only [hp,ne_comm]
  refine ⟨R,fun p => ?_,fun z hz => ?_,?_⟩
  · rcases hor p with hp|hp
    · simpa [hp] using hl (t p)
    simpa [hp] using (hl (t p)).symm
  · have heq : boundary g z = crossing g (fun _ => 1) z := by
      simp only [boundary,jump,crossing,ite_not]
    have h4 := hg.cuts z hz
    rw [heq,hc] at h4
    simpa only [crossing,card_filter] using h4
  rintro k ⟨f,hf,hb,hcut⟩
  refine ⟨fun j e => f j (t.symm e),fun j e => hf j _,fun e => hb _,fun j z hz => ?_⟩
  simpa only [hc,t.symm_apply_apply] using hcut j z hz

#print axioms Quartic.rotation_cover

end Paired

#print axioms connected_parity_cut_iff

end RailBridge
