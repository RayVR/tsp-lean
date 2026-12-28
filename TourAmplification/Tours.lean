import TourAmplification.Increase
import TourAmplification.Joint
import FourThirds

/-!
# Consequences for the two metric conjectures

A bound through 12n + 2 cities implies a strict bound through n cities
at each positive fractional value. The path test needs no degree equations.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section
open RailBridge PairMeanCost FractionalCuts CutObjectives TSPRealTours
open SymmetricLimits

/-- Count one closed walk and two copies of an open walk on the same graph. -/
def Joint (d : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (g : E → V × V) (x w : E → ℝ)
    (s t : V) (L : ℝ), Data d g x w L → s ≠ t →
    (∀ f : V → Bool, Nonconstant f → (if f s = f t then 2 else 1) ≤ mass g x f) →
    ∃ m n, Spans g m ∧ Ends g m s t 0 ∧ Spans g n ∧ Ends g n s t 1 ∧
      price w m + 2*price w n ≤ 4*L

variable {V : Type} [Fintype V] [DecidableEq V] {x c : V → V → ℝ}
    {s t r : V} {d : ℕ} {G ρ : ℝ}

/-- Deletion of one edge gives a path test on the same vertices.
Count its price twice to close the two open walks. -/
theorem Joint.tour (h : Joint d) (hd : d = 0 ∨ d = 2) (hv : 3 ≤ Fintype.card V)
    (r : V) (hx : SubtourFeasible x) (hgrid : NatScaled d x)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c x := by
  obtain ⟨y,i,j,hy,hy',hcost,hij,he,hm⟩ := select hd hv hx hgrid c
  obtain ⟨m,n,hmc,hmp,hnc,hnp,hb⟩ := h V (Pair V) _ _ _ i j _
    (removed_data hy hij hy' hm hs hn) hij (removed_cut hv hy hij)
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l,hl,ha⟩ := close hs hz ht r m 0 (s := i) (t := j)
    (fun u hu _ => hmc u hu) (fun _ => hmc) hmp
  obtain ⟨a,h',hd'⟩ := close hs hz ht r n 1 (s := i) (t := j)
    (fun u hu _ => hnc u hu) (fun _ => hnc) hnp
  norm_num at ha hd'
  by_cases hle : pathCost c r l r ≤ 4/3 * objective c x
  · exact ⟨l,hl,hle⟩
  refine ⟨a,h',?_⟩
  linarith only [ha,hd',hb,hcost,mul_le_mul_of_nonneg_right he (hn i j),hn i j,hle]

/-- A non-strict guarantee through 12n + 2 gives strictness at n. -/
theorem strict (hd : d = 0 ∨ d = 2) (hv : 2 ≤ Fintype.card V) (r : V)
    (hx : SubtourFeasible x) (hgrid : NatScaled d x)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hp : 0 < objective c x)
    (h : ∀ (U : Type) [Fintype U] [DecidableEq U], 3 ≤ Fintype.card U →
      Fintype.card U ≤ 12*Fintype.card V+2 →
      ∀ (r : U) (y : U → U → ℝ), SubtourFeasible y → NatScaled d y →
      ∀ c : U → U → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4/3 : ℝ) * objective c y) :
    ∃ l, IsTour r l ∧ pathCost c r l r < 4/3 * objective c x := by
  by_contra! hgap
  obtain ⟨n,h3,hupper,L,M,⟨U,fU,de,a,p,y,hu,hy,hsc,hcost,hps,hpz,hpn,hpt,hlo⟩,hlt⟩ :=
    grow hd hv hx hgrid hs hz hn ht hgap (by positivity) (by norm_num) le_rfl
      (k := 4) (by decide) (by norm_num)
  obtain ⟨l,hm,hle⟩ := h U (by omega) (by omega) a y hy hsc p hps hpz hpn hpt
  linarith [hlo l hm]

theorem real_iff_joint : FourThirdsBound ↔ Joint 0 := by
  rw [four_thirds_iff_anchored]
  constructor
  · intro h V E _ _ g x w s t L hg hne hcuts
    exact hg.joint Even.zero hne hcuts (fun U _ _ hu a y hy _ => h U hu a y hy)
  intro h V _ _ hv r x hx c hs hz hn ht
  exact h.tour (Or.inl rfl) hv r hx (fun _ _ => ⟨0,by simp⟩) hs hz hn ht

theorem half_iff_joint : HalfIntegralBound ↔ Joint 2 := by
  rw [half_integral_iff_anchored]
  constructor
  · intro h V E _ _ g x w s t L hg hne hcuts
    apply hg.joint (by decide) hne hcuts
    simpa only [NatScaled,Nat.cast_ofNat] using h
  intro h V _ _ hv r x hx hgrid c hs hz hn ht
  exact h.tour (Or.inr rfl) hv r hx (by simpa [NatScaled] using hgrid) hs hz hn ht

#print axioms strict
#print axioms real_iff_joint
#print axioms half_iff_joint

end
end TourAmplification
