import ChainSplitLift
import ChainCore
import PortRigid
import MarkedSplitCover
import MarkedAtoms
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Odd port cycles at strict extreme points

An even cycle permits an alternating change of its edge weights.
This change preserves the sums at each port and contradicts uniqueness.
-/

namespace TightChain
open Finset FractionalCuts RailBridge RailBridge.Paired
open RailBridge.Subdivision RailBridge.Subdivision.LineCore

noncomputable section

private theorem alternating_arc {U : Type} [Fintype U]
    (R : Equiv.Perm U) (p : U) (hn : ¬ ∃ n : ℕ, Odd n ∧ (R ^ n) p = p) :
    ∃ z : U → ℝ, z p ≠ 0 ∧ ∀ q, z (R q) = -z q := by
  classical
  have h : ¬ (R ^ 2).SameCycle (R p) p := by
    intro he
    obtain ⟨n,hn'⟩ := he.exists_nat_pow_eq
    exact hn ⟨2*n+1,⟨n,rfl⟩,by rw [pow_succ,pow_mul,Equiv.Perm.mul_apply,hn']⟩
  let a (u : U) : ℝ := if (R ^ 2).SameCycle (R p) u then 1 else 0
  have ha (q : U) : a (R (R q)) = a q := by
    have e : R (R q) = (R ^ 2) q := by simp [pow_two]
    simp only [a,e,Equiv.Perm.sameCycle_apply_right]
  refine ⟨fun u => a u - a (R u),?_,?_⟩
  · simp [a,h,Equiv.Perm.SameCycle.rfl]
  · intro q
    dsimp only
    rw [ha q]
    ring

variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Equiv.Perm (I × Bool)}

private theorem rotation_no_two (hn : 4 ≤ Fintype.card I) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card)
    (hs : SixCuts (fun p => (p.1,(R p).1))) (p) : R (R p) ≠ p := by
  intro he
  have h := SixCuts.simple (rotation_quartic hR h4) hs hn _ _ (hR p)
  rw [rotation_star hR,rotation_star hR] at h
  have hn' : p ≠ R p := fun e => hR p (congrArg Prod.fst e)
  have hsub : {p,R p} ⊆ incident R p.1 ∩ incident R (R p).1 := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl <;> simp [incident,he]
  have hc := (card_le_card hsub).trans h
  rw [card_pair hn'] at hc
  omega

variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
  [∀ i, OrderTop (W i)] [∀ i, OrderBot (W i)]
  {x : (Σ i, W i) → (Σ i, W i) → ℝ}

private theorem strict_odd_ports
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hs : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card → 2 < cutWeight x (armUnion W S))
    (hw : ∀ p q, 2 * portWeight legPort x p q =
      (if R p = q then 1 else 0) + (if R q = p then 1 else 0))
    (htwo : ∀ p, R (R p) ≠ p) (p : I × Bool) : ∃ n : ℕ, Odd n ∧ (R ^ n) p = p := by
  by_contra hn
  obtain ⟨z,hz,hz'⟩ := alternating_arc R p hn
  let w := portWeight legPort x
  let b (a d : I × Bool) := w a d +
    ((if R a = d then z a else 0) + if R d = a then z d else 0)
  have hf : SubtourFeasible x := hx.1
  have hb (a d) : b a d = b d a := by
    have h : w a d = w d a := portWeight_symm legPort hf.symm a d
    dsimp only [b]
    rw [h,add_comm (if R a = d then z a else 0)]
  have hb0 (a d) (ha : portWeight legPort x a d = 0) : b a d = 0 := by
    have h := hw a d
    rw [ha] at h
    dsimp only [b,w]
    split_ifs at h ⊢ <;> norm_num [ha] at *
  have hr (a) : (∑ d, b a d) = ∑ d, portWeight legPort x a d := by
    have h := hz' (R.symm a)
    rw [Equiv.apply_symm_apply] at h
    have eq (d) : R d = a ↔ d = R.symm a := R.eq_symm_apply.symm
    simp only [b,w,sum_add_distrib,eq]
    simp [h]
  have he : b = w := port_rigid hx ht hb hb0 hr
    (fun S h₁ h₂ h => absurd h (hs S h₁ h₂).ne')
  have hc := congrFun (congrFun he p) (R p)
  simp [b,htwo,hz] at hc

/-- With strict cuts between groups of blocks, all port cycles have odd length. -/
theorem strict_chain_split (hn : 4 ≤ Fintype.card I)
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hs : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card → 2 < cutWeight x (armUnion W S)) :
    ∃ R : Equiv.Perm (I × Bool), (∀ p, p.1 ≠ (R p).1) ∧
      (∀ p q, 2 * portWeight legPort x p q =
        (if R p = q then 1 else 0) + (if R q = p then 1 else 0)) ∧
      (∀ f : I → Bool, PathSubtour.Nonconstant f →
        4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card) ∧
      SixCuts (fun p => (p.1,(R p).1)) ∧
      (∀ p, ∃ n : ℕ, Odd n ∧ (R ^ n) p = p) ∧
      ∀ k, SplitCover R k → WalkBudget x k := by
  letI : ∀ i, Nontrivial (W i) := fun i => by
    obtain ⟨v,hv,_⟩ := strict_union_top hn hx ht hs i
    exact ⟨v,⊤,hv⟩
  have hf : SubtourFeasible x := hx.1
  have hi := strict_union_half hx ht hs
  obtain ⟨R,hR,hw,h4,hl⟩ := chain_split_lift hf hi ht
  have h6 : SixCuts (fun p => (p.1,(R p).1)) := by
    intro S h₁ h₂
    have h := rotation_cut hw S
    have h' := three_le_cutWeight_armUnion hf hi hs h₁ h₂
    have hle : (6:ℝ) ≤ (boundary (fun p => (p.1,(R p).1)) (fun i => decide (i ∈ S)) : ℝ) :=
      by linarith
    exact_mod_cast hle
  exact ⟨R,hR,hw,h4,h6,strict_odd_ports hx ht hs hw (rotation_no_two hn hR h4 h6),hl⟩

#print axioms strict_chain_split

end
end TightChain
