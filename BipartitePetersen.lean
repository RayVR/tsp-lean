import CoreResidues
import PetersenFour
import SplitSuffices
import PetersenWalks

/-!
# Sharp walk counts on simple bipartite graphs

No split or odd quota occurs in these graph partitions.
One graph gives all the stated lower and upper bounds at the same time.
-/

namespace Petersen

open Finset FractionalCuts RailBridge RailBridge.Subdivision

/-- The edge threshold also holds on a simple bipartite graph.
For even d the theorem gives the minimum maximum load up to 3d − 2 walks. -/
theorem bipartite_threshold (n d : ℕ) (hd : 1 ≤ d) (hn : 15 * (d + 1) ≤ n) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (R : Equiv.Perm (I × Bool)),
      Fintype.card I = 8 * n ∧
      (∀ p, p.1 ≠ (R p).1) ∧
      Function.Injective (fun p ↦ s(p.1, (R p).1)) ∧
      (∃ z : I → Bool, ∀ p, z p.1 ≠ z (R p).1) ∧
      (∀ g : I × Bool → Bool, (∀ p, g p = g (R p)) → ∀ p q, g p = g q) ∧
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) ∧
      (∀ i, (LineCore.incident R i).card = 4) ∧
      (∀ k, CoreCover R k ↔ Even k ∨ d ≤ k) ∧
      (∀ k, 0 < k →
        ((∃ f : Fin (3 * k) → I × Bool → ℕ,
          (∀ j i, Even (∑ p ∈ LineCore.incident R i, f j p)) ∧
          (∀ j, Connected (fun p : I × Bool ↦ (p.1,(R p).1))
            (univ.filter fun p ↦ 0 < f j p)) ∧
          ∀ p, (∑ j, f j p) = 2 * k) ↔ Even k ∨ d ≤ k)) ∧
      (Even d → ∀ m, m + 2 ≤ 3 * d →
        IsLeast (edgeLoads R m) ((2 * m + 2) / 3 + if m % 6 = 3 then 1 else 0)) := by
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨x,hx,hu,_,_,⟨L,_,_,hc,hmin,_,hv⟩,hs,_⟩ := walk_threshold r d hd (by simpa using hn)
  have hden (i j : Fin n) : ∃ m : ℕ, (2 : ℝ) * x i j = m := by
    rcases hu i j with h | h | h
    · exact ⟨0,by norm_num [h]⟩
    · exact ⟨1,by norm_num [h]⟩
    exact ⟨2,by norm_num [h]⟩
  have hw := Four.four_packing hc (fun i => by have := hmin i; omega) hx.1 hv
  obtain ⟨I,hI,dI,R,hcard,hR,hi,hz,hc,h4,hb,hk⟩ :=
    half_rotation_lift (x := x) (by simp; omega) hx.1 hden
  letI : Fintype I := hI
  letI : DecidableEq I := dI
  have ht (k) := (hk k).trans (hs k)
  have hfour := (hb 4 3 (by decide)).mpr hw
  exact ⟨I,hI,dI,R,by simpa using hcard,hR,hi,hz,hc,h4,
    fun i => (LineCore.split hR i).2.2.2.2,ht,
    fun k hk => (core_cover_iff_partition R hk).symm.trans (ht k),
    fun he _ hm => sharp_all_counts R hR h4 he ht hfour hm⟩

#print axioms bipartite_threshold

end Petersen
