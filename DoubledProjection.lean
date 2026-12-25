import DoubledPaths
import ConnectedParityCut

/-!
# Port quotas from the ordinary connected parity-cut condition

Assign two edge labels to each path step. Each label has its own quota.
A cap edge has just one label, so it cannot occur two times in a row.
-/

namespace RailBridge.Subdivision.Doubled

open Finset LineCore CutParityLaw

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}
    {k n : ℕ}

/-- The projection keeps each cap count and permits a quota loss of
at most two rows for each complete set of omitted steps. -/
theorem project (hR : ∀ p, p.1 ≠ (R p).1) (hn : 1 ≤ n)
    (h : SimpleCover (graph R n) k) :
    ∃ b : Fin (3*k) → I × Bool → ℕ,
      (∀ j i, Even (∑ p ∈ incident R i, b j p)) ∧
      (∀ j, Connected (fun p : I × Bool => (p.1,(R p).1))
        (univ.filter fun p => 0 < b j p)) ∧
      (∀ j p, b j p ≤ 1) ∧ (∀ p, (∑ j, b j p) ≤ 2*k) ∧
      ∀ i, ∃ t, n*t ≤ k ∧
        (∑ j, if Odd (∑ p ∈ side R (i,false), b j p) then 1 else 2) ≤ 4*k+2*t := by
  obtain ⟨f,hf,hs,hc⟩ := h
  let b (j) (p : I × Bool) := f j (.inr p)
  have hb (p) : ∑ j, b j p ≤ 2*k := hs (.inr p)
  have hw (i) (s : Fin n) : ∑ j, step (f j) i s ≤ 4*k := by
    simp only [step, sum_add_distrib]
    have := hs (.inl (i,s,true))
    have := hs (.inl (i,s,false))
    omega
  obtain ⟨a,ha,he,hcon⟩ := port_counts_of_steps (L := fun _ => n) (fun _ => hn) hR
    (fun j => step (f j)) b hw (by
      intro j g hg
      let z := fun v : City I n => g ⟨v.1,v.2⟩
      have hz : PathSubtour.Nonconstant z := by
        obtain ⟨u,v,h⟩ := hg
        exact ⟨(u.1,u.2),(v.1,v.2),h⟩
      have h := hc j z hz
      rw [crossing_eq] at h
      exact h)
  obtain ⟨hd,hc',hq⟩ := port_parity_bound hR ha hb he hcon
  exact ⟨b,hd,hc',fun j p => hf j (.inr p),hb,hq⟩

/-- A path longer than the multiplier forces the full quota. -/
theorem simple_of_cover (hR : ∀ p, p.1 ≠ (R p).1) (hn : k < n)
    (h : SimpleCover (graph R n) k) :
    ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f := by
  obtain ⟨b,he,hc,hb,hs,hq⟩ := project hR (by omega) h
  refine ⟨b,he,fun i => ?_,hc,hb,hs⟩
  obtain ⟨t,ht,hl⟩ := hq i
  have hle : t ≤ k / n := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by rwa [mul_comm])
  rw [Nat.div_eq_of_lt hn] at hle
  have := parity_load (fun j => ∑ p ∈ side R (i,false), b j p)
  omega

/-- An unbounded sequence of path lengths suffices.
The probabilities and the denominators can depend on the length. -/
theorem simple_of_unbounded (hR : ∀ p, p.1 ≠ (R p).1)
    (h : ∀ N, ∃ n ≥ N, ConnectedParityCut (graph R n)) :
    ∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f := by
  apply split_limit (R := R) 1
  intro N hN
  obtain ⟨n,hn,hc⟩ := h N
  obtain ⟨k,hk,hs⟩ := connected_parity_cut_iff.mp hc
  obtain ⟨b,he,hc,hb,hs,hq⟩ := project hR (by omega) hs
  refine ⟨k,hk,b,he,hc,hb,hs,fun i => ?_⟩
  obtain ⟨t,ht,hl⟩ := hq i
  exact ⟨t,(Nat.mul_le_mul_right t hn).trans ht,hl⟩

#print axioms simple_of_cover
#print axioms simple_of_unbounded

end RailBridge.Subdivision.Doubled
