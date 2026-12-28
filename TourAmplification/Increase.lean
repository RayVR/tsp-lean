import TourAmplification.Gain
import PositiveMetrics
import MetricMaximum

/-!
# A strict increase of every positive ratio above one

A zero distance between distinct cities permits deletion of a duplicate.
The remaining distances admit amplification. Scale zero places no
restriction on the entries. Scale two keeps half integrality.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section
open RailBridge PairMeanCost FractionalCuts CutObjectives TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V] {x c : V → V → ℝ}
    {s t r : V} {d : ℕ} {G ρ : ℝ}

theorem grow
    (hd : d = 0 ∨ d = 2) (hv : 2 ≤ Fintype.card V)
    (hx : SubtourFeasible x) (hgrid : NatScaled d x)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hl : ∀ l, IsTour r l → G ≤ pathCost c r l r)
    (hG : 0 < G) (hρ : 1 < ρ) (hgap : ρ * objective c x ≤ G)
    {k : ℕ} (hk : 2 ≤ k) (hsize : (k : ℝ) + 1 < ρ * k) :
    ∃ n, 3 ≤ n ∧ n ≤ Fintype.card V ∧
      ∃ L M, Realizes d (3*(k*n)+2) L M ∧ ρ*L < M := by
  generalize hcard : Fintype.card V = N
  induction N using Nat.strong_induction_on generalizing V with
  | h N ih =>
  have hr : 0 ≤ ρ := by linarith
  have hv' : 3 ≤ Fintype.card V := by
    by_contra! h
    obtain ⟨l,hm,hv⟩ := two_city_tour (by omega) r hx c hs
    have ht' := (hl l hm).trans_eq hv
    have hp := hG.trans_le ht'
    linarith [mul_lt_mul_of_pos_right hρ hp]
  by_cases hpos : ∀ i j, i ≠ j → 0 < c i j
  · exact ⟨_,hv',hcard.le,gain hd hv' hx hgrid hs hz hn ht hl hpos hρ hgap hk hsize⟩
  push_neg at hpos
  obtain ⟨i,j,hij,h0⟩ := hpos
  have hzero := h0.antisymm (hn i j)
  obtain ⟨v, a, hvr, hva, hva0⟩ : ∃ v a, v ≠ r ∧ v ≠ a ∧ c v a = 0 := by
    by_cases hir : i = r
    · exact ⟨j, i, hir ▸ hij.symm, hij.symm, by rw [hs, hzero]⟩
    exact ⟨i, j, hir, hij, hzero⟩
  let W := {u : V // u ≠ v}
  let e : Option W ≃ V := Equiv.optionSubtypeNe v
  have hcardW : Fintype.card W + 1 = Fintype.card V := by
    rw [← Fintype.card_option, Fintype.card_congr e]
  have htwo : 2 ≤ Fintype.card W := by omega
  obtain ⟨z, hfeas, _, hzgrid, hcost⟩ :=
    fractional_metric_deletion htwo (HalfCuts.subtourFeasible_relabel e hx)
  have hprice := hcost (fun u w ↦ c (e u) (e w))
    (fun _ _ ↦ hs _ _) (fun _ _ _ ↦ ht _ _ _)
  rw [HalfCuts.objective_relabel] at hprice
  simp only [e, Equiv.optionSubtypeNe_some] at hprice
  have hlt : Fintype.card W < N := by omega
  have hl' (l) (hm : IsTour (⟨r,hvr.symm⟩ : W) l) :
      G ≤ pathCost (fun i j : W => c i.1 j.1) ⟨r,hvr.symm⟩ l ⟨r,hvr.symm⟩ := by
    obtain ⟨l',hm',he⟩ := insert_duplicate_tour c hs ht hvr hva hva0 l hm
    exact (hl l' hm').trans_eq he
  have hsc : NatScaled d z := hzgrid d (fun i j => hgrid (e i) (e j))
  obtain ⟨n,hm,hn',h⟩ := ih _ hlt (V := W) (c := fun i j : W => c i.1 j.1)
    (x := z) (r := ⟨r,hvr.symm⟩) htwo hfeas hsc (fun _ _ => hs _ _)
    (fun _ => hz _) (fun _ _ => hn _ _) (fun _ _ _ => ht _ _ _) hl'
    ((mul_le_mul_of_nonneg_left hprice hr).trans hgap) rfl
  exact ⟨n,hm,hn'.trans hlt.le,h⟩

/-- The larger ratio can have fractional value one and an exact minimum tour. -/
theorem increase
    (hd : d = 0 ∨ d = 2) (hv : 2 ≤ Fintype.card V)
    (hx : SubtourFeasible x) (hgrid : NatScaled d x)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hl : ∀ l, IsTour r l → G ≤ pathCost c r l r)
    (hG : 0 < G) (hρ : 1 < ρ) (hgap : ρ * objective c x ≤ G)
    {k : ℕ} (hk : 2 ≤ k) (hsize : (k : ℝ) + 1 < ρ * k) :
    ∃ (N : ℕ) (τ : ℝ), 3 ≤ N ∧ N ≤ 3*(k*Fintype.card V)+2 ∧ ρ < τ ∧
      ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (a : U) (w y : U → U → ℝ),
      Fintype.card U = N ∧ SubtourFeasible y ∧ NatScaled d y ∧ objective w y = 1 ∧
      (∀ i j, w i j = w j i) ∧ (∀ i, w i i = 0) ∧ (∀ i j, 0 ≤ w i j) ∧
      (∀ i j k, w i k ≤ w i j + w j k) ∧
      (∀ l, IsTour a l → τ ≤ pathCost w a l a) ∧ ∃ l, IsTour a l ∧ pathCost w a l a = τ := by
  obtain ⟨n,h3,hupper,L,M,⟨U,fU,de,a,p,y,hu,hy,hsc,hcost,hps,hpz,hpn,hpt,hlo⟩,hlt⟩ :=
    grow hd hv hx hgrid hs hz hn ht hl hG hρ hgap hk hsize
  have hv' : 3 ≤ Fintype.card U := by
    have := Nat.mul_pos (show 0 < k by omega) (show 0 < n by omega)
    omega
  have hg (l) (hm : IsTour a l) : ρ * objective p y < pathCost p a l a :=
    ((mul_le_mul_of_nonneg_left hcost (by linarith : 0 ≤ ρ)).trans_lt hlt).trans_le (hlo _ hm)
  obtain ⟨w,τ,hwz,hws,hwn,hwt,he,hτ,hb,⟨z,⟨_,_,l,hm,he'⟩,heq⟩,_⟩ :=
    metric_maximum hv' a hy p hpz hps hpn hpt ρ hg
  refine ⟨_,τ,hv',?_,hτ,U,_,_,a,w,y,rfl,hy,hsc,he,hws,hwz,hwn,hwt,?_,
    l,hm,(he' w hws).symm.trans heq⟩
  · rw [hu]
    gcongr
  intro t ht'
  obtain ⟨b,hb',hval⟩ := TourHull.mem_of_tour hv' ht'
  exact (hb b hb').trans_eq (hval w hws)

#print axioms increase

end
end TourAmplification
