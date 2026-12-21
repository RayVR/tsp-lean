import LegPortReduction
import GraphRepresentation
import PortOrientation

/-!
# Orient the external copies of a half-integral point

Each port has external weight one. Thus one edge enters each port
and one leaves it. The orientation keeps the city at each end.
-/

namespace TightChain
open Finset FractionalCuts RailBridge

noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {x : V → V → ℝ}

omit [Fintype I] in
private theorem exterior_copies (port : V → I × Bool) (hx : SubtourFeasible x)
    (hi : ∀ u v, ∃ n : ℕ, 2 * x u v = n) :
    ∃ (E : Type) (_ : Fintype E) (g : E → V × V),
      (∀ e, (port (g e).1).1 ≠ (port (g e).2).1) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        (∑ e, c (g e).1 (g e).2) = ∑ u, ∑ v, externalWeight port x u v * c u v := by
  obtain ⟨D,hD,f,_,_,_,hf⟩ := graph_representation hx 4 (by decide) (by
    intro u v
    obtain ⟨n,hn⟩ := hi u v
    exact ⟨n, by push_cast; linarith⟩)
  let P (e : D) := (port (f e).1).1 ≠ (port (f e).2).1
  refine ⟨{e // P e}, inferInstance, fun e => f e, fun e => e.property, ?_⟩
  intro c hc
  let d (u v : V) := if (port u).1 ≠ (port v).1 then c u v else 0
  have hd : ∀ u v, d u v = d v u := by
    intro u v
    dsimp [d]
    simp only [eq_comm (a := (port u).1),hc u v]
  have h := graphPoint_cost 4 f d hd
  rw [← hf,objective] at h
  have he : (∑ u, ∑ v, d u v * x u v) =
      ∑ u, ∑ v, externalWeight port x u v * c u v := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp [d,externalWeight]
    split_ifs <;> ring
  have hu : (∑ e, d (f e).1 (f e).2) = ∑ e : {e // P e}, c (f e).1 (f e).2 := by
    change (∑ e, if (port (f e).1).1 ≠ (port (f e).2).1 then c (f e).1 (f e).2 else 0) = _
    rw [← sum_filter]
    exact sum_subtype _ (fun e => by simp [P]) (fun e => c (f e).1 (f e).2)
  rw [he,hu] at h
  norm_num at h
  linarith

omit [Fintype I] in
private theorem exterior_ends (port : V → I × Bool) (hx : SubtourFeasible x) (z : V → ℝ) :
    (∑ u, ∑ v, externalWeight port x u v * (z u + z v)) =
      2 * ∑ u, externalMass port x u * z u := by
  have h : (∑ u, ∑ v, externalWeight port x u v * z v) =
      ∑ u, ∑ v, externalWeight port x u v * z u := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp [externalWeight]
    simp only [eq_comm (a := (port v).1), hx.symm v u]
  simp only [mul_add,sum_add_distrib,h,two_mul,externalMass,sum_mul]

/-- Keep the two cities at each port and orient its two external edges. -/
theorem oriented_exterior (port : V → I × Bool) (hx : SubtourFeasible x)
    (hi : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    (hu : ∀ p, ∑ q, portWeight port x p q = 1) :
    ∃ (R : Equiv.Perm (I × Bool)) (A B : I × Bool → V),
      (∀ p, port (A p) = p) ∧ (∀ p, port (B p) = p) ∧ (∀ p, p.1 ≠ (R p).1) ∧
      (∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        (∑ p, c (A p) (B (R p))) = ∑ u, ∑ v, externalWeight port x u v * c u v) ∧
      ∀ z : V → ℝ, (∑ p, (z (A p) + z (B p))) =
        2 * ∑ u, externalMass port x u * z u := by
  classical
  obtain ⟨E,hE,g,hl,hcost⟩ := exterior_copies port hx hi
  let f (e : E) := (port (g e).1,port (g e).2)
  have hd (p : I × Bool) :
      (univ.filter fun e => (f e).1 = p ∨ (f e).2 = p).card = 2 := by
    let z (u : V) : ℝ := if port u = p then 1 else 0
    have h := hcost (fun u v => z u + z v) (fun u v => add_comm _ _)
    rw [exterior_ends port hx z] at h
    have hm : (∑ u, externalMass port x u * z u) = 1 := by
      simpa only [z,mul_ite,mul_one,mul_zero,← sum_filter,portWeight_sum_right] using hu p
    have he (e : E) : z (g e).1 + z (g e).2 =
        if (f e).1 = p ∨ (f e).2 = p then (1:ℝ) else 0 := by
      have hne : port (g e).1 ≠ port (g e).2 :=
        fun h => hl e (congrArg Prod.fst h)
      by_cases h₁ : port (g e).1 = p
      · have h₂ := (h₁ ▸ hne : p ≠ port (g e).2).symm
        simp [z,f,h₁,h₂]
      · simp [z,f,h₁]
    simp_rw [he,hm] at h
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_one] at h
    exact_mod_cast h
  obtain ⟨R,φ,hφ⟩ := port_orientation f hl hd
  have ht (p : I × Bool) : ∃ a b : V, port a = p ∧ port b = R p ∧ p.1 ≠ (R p).1 ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        c a b = c (g (φ.symm p)).1 (g (φ.symm p)).2 := by
    have h := hφ (φ.symm p)
    rw [Equiv.apply_symm_apply] at h
    rcases Sym2.eq_iff.mp h with h | h
    · exact ⟨_,_,h.1.symm,h.2.symm,by rw [congrArg Prod.fst h.1,congrArg Prod.fst h.2]; exact hl _,fun _ _ => rfl⟩
    · exact ⟨_,_,h.1.symm,h.2.symm,by rw [congrArg Prod.fst h.1,congrArg Prod.fst h.2]; exact (hl _).symm,
        fun _ hc => hc _ _⟩
  choose A D hA hD hR he using ht
  let B (p : I × Bool) := D (R.symm p)
  have hB (p) : port (B p) = p := by simp [B,hD]
  have hC (c : V → V → ℝ) (hc : ∀ u v, c u v = c v u) :
      (∑ p, c (A p) (B (R p))) = ∑ u, ∑ v, externalWeight port x u v * c u v := by
    rw [← hcost c hc,← Equiv.sum_comp φ.symm (fun e => c (g e).1 (g e).2)]
    exact sum_congr rfl fun p _ => by simpa [B] using he p c hc
  refine ⟨R,A,B,hA,hB,hR,hC,?_⟩
  intro z
  have h := hC (fun u v => z u + z v) (fun u v => add_comm _ _)
  rw [exterior_ends port hx z,sum_add_distrib,
    Equiv.sum_comp R (fun p => z (B p))] at h
  rwa [sum_add_distrib]

/-- A port row is half the sum of its two neighbors, with multiplicity. -/
theorem rotation_weights (port : V → I × Bool) (hx : SubtourFeasible x)
    (R : Equiv.Perm (I × Bool)) (A B : I × Bool → V)
    (hA : ∀ p, port (A p) = p) (hB : ∀ p, port (B p) = p)
    (hcost : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      (∑ p, c (A p) (B (R p))) = ∑ u, ∑ v, externalWeight port x u v * c u v)
    (p q : I × Bool) :
    2 * portWeight port x p q =
      (if R p = q then 1 else 0) + (if R q = p then 1 else 0) := by
  let d (a b : I × Bool) : ℝ :=
    (if a = p ∧ b = q then 1 else 0) + (if a = q ∧ b = p then 1 else 0)
  have hd (a b) : d a b = d b a := by
    simp only [d, and_comm (a := b = p),and_comm (a := b = q)]
    rw [add_comm]
  have h := hcost (fun u v => d (port u) (port v)) (fun _ _ => hd _ _)
  rw [← sum_portWeight_mul port x d] at h
  have hp (a b : I × Bool) :
      (∑ u, ∑ v, portWeight port x u v * (if u = a ∧ v = b then 1 else 0)) =
        portWeight port x a b := by
    simp [ite_and,mul_ite]
  have hq (a b : I × Bool) :
      (∑ u, if u = a ∧ R u = b then (1:ℝ) else 0) = if R a = b then 1 else 0 := by
    simp [ite_and]
  simp only [hA,hB,d,mul_add,sum_add_distrib,hp,hq,portWeight_symm port hx.symm q p] at h
  rw [two_mul]
  exact h.symm

#print axioms oriented_exterior
#print axioms rotation_weights
end
end TightChain
