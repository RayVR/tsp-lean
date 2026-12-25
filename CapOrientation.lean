import ForcedArcs
import SimpleCoverLift

/-!
# After an orientation only the cap directions can change

The remaining heads are a permutation of the tips. The new permutation
has the same edge counts as the old one, also after contraction of the paths.
-/

namespace RailBridge.Subdivision.Triangles

open Finset FractionalCuts RailMixture

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {f g : City I (n+2) → City I (n+2)}
  {r : City I (n+2)} {x : City I (n+2) → City I (n+2) → ℝ}

/-- In each orientation with two distinct heads the outgoing pairs
agree with a rotation of the original undirected caps. -/
theorem orientation_rotation (hR : ∀ p, p.1 ≠ (R p).1) (hv : Value r R x)
    (hd : ∀ i, f i ≠ g i)
    (ha : ∀ c : City I (n+2) → City I (n+2) → ℝ, (∀ u v, c u v = c v u) →
      (∑ i, (c i (f i) + c i (g i))) = 2 * objective c x) :
    ∃ S : Equiv.Perm (I × Bool), (∀ p, p.1 ≠ (S p).1) ∧ Value r S x ∧
      (∀ c : I → I → ℝ, (∀ i j, c i j = c j i) →
        (∑ p, c p.1 (R p).1) = ∑ p, c p.1 (S p).1) ∧
      ∀ v, s(f v,g v) = s(rise S v,fall S v) := by
  have he := fun c hs => (ha c hs).trans (arm_cost hv c hs).symm
  obtain ⟨w,hw,hc⟩ := cap_arcs hd he
  have ht (a : City I (n+2) → ℝ) : (∑ p, a (w p)) = ∑ p, a (tip _ p) := by
    have h := hc (fun u v => a u + a v) (fun _ _ => add_comm _ _)
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp R (fun p => a (tip _ p))] at h
    exact add_left_cancel h
  obtain ⟨S,hS⟩ := match_totals (a := w) (b := tip (n+2)) ht
  have htips (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ i j, c i j = c j i) :
      (∑ p, c (tip _ p) (tip _ (R p))) = ∑ p, c (tip _ p) (tip _ (S p)) := by
    simp only [hS,hc c hs]
  have hsum (c : I → I → ℝ) (hs : ∀ i j, c i j = c j i) :
      (∑ p, c p.1 (R p).1) = ∑ p, c p.1 (S p).1 :=
    htips (fun u v => c u.1 v.1) (fun _ _ => hs _ _)
  refine ⟨S,fun p => ?_,fun c hs => ?_,hsum,?_⟩
  · have h := hsum (fun i j => if i = j then 1 else 0)
      (fun i j => if_congr eq_comm rfl rfl)
    have hz : (∑ q, if q.1 = (S q).1 then (1 : ℝ) else 0) = 0 := by
      rw [← h]
      simp [hR]
    have hn := (sum_eq_zero_iff_of_nonneg (fun _ _ => by split <;> norm_num)).mp hz p (mem_univ _)
    simpa using hn
  · rw [hv c hs]
    simp only [portSum,portCity_rails,htips c hs]
  have ht (p : I × Bool) :
      s(f (tip _ p),g (tip _ p)) = s(rise S (tip _ p),fall S (tip _ p)) := by
    rw [hw,tip_heads,hS]
  rintro ⟨i,t⟩
  induction t using Fin.cases with
  | zero => exact ht (i,false)
  | succ t =>
    induction t using Fin.lastCases with
    | last => exact ht (i,true)
    | cast t =>
      have hm := (forced_steps hd he).1 i t
      dsimp only at hm
      rw [hm,fall_succ,fall_succ,Fin.succ_castSucc,rise_cast,rise_cast]

/-- A packing at one length gives the ordinary connected parity cuts.
Port quotas are unnecessary for this conclusion. -/
theorem cover_of_hull (hR : ∀ p, p.1 ≠ (R p).1) (h : InHull R n) :
    ConnectedParityCut (fun p => (p.1,(R p).1)) := by
  obtain ⟨a,U,m,hu,hi,ho,ht⟩ := h
  obtain ⟨q,hq,hp⟩ := hu.unit_packing hi ht
  obtain ⟨b,hd,hc,hb,hs,_,_⟩ := odd_projection hR hu hi ho hp
  refine connected_parity_cut_iff.mpr ⟨q,hq,b,hb,hs,fun j => ?_⟩
  apply (even_load_iff _ hR (b j)).mpr
  exact ⟨fun i => by rw [rotation_degree hR]; exact hd j i,hc j⟩

#print axioms orientation_rotation
#print axioms cover_of_hull

end RailBridge.Subdivision.Triangles
