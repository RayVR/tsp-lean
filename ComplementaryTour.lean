import FactorCuts
import CutFee
import CapWalk
import DirectedPrice

/-!
# Two complementary factors with a bound on the cost of repairs

A factor and its complement use each cap edge one time in total.
The cost of the necessary connections depends on cuts that respect
one of the factors.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] [Nontrivial V]

/-- The two ports of each rail are its first and last cities. -/
def portCity (r : V) (L : I → List V) (j : I × Bool) : V :=
  if j.2 then D r L j.1 else H r L j.1

/-- Cost of all cap edges at unit weight. -/
def portSum (r : V) (L : I → List V) (C : Equiv.Perm (I × Bool)) (c : V → V → ℝ) : ℝ :=
  ∑ j, c (portCity r L j) (portCity r L (C j))

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V] [Nontrivial V] in
theorem portCity_mem (r : V) (L : I → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (j : I × Bool) : portCity r L j ∈ L j.1 := by
  unfold portCity
  split
  · exact D_mem r L hL _
  · exact H_mem r L hL _

/-- Replace the part of each factor on `T` by the same set `Y`.
The replacement must preserve parity and connect all ends of the edges in `T`.
Only cuts that respect `T` enter the bound on repair costs. -/
theorem complementary_tour
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool))
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (T Y : Finset (I × Bool)) (hy : Y ⊆ T)
    (k : ℕ) (hk : 0 < k)
    (hcut : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      (∀ j ∈ T, g j.1 = g (C j).1) →
      (∀ b, (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card ≤
        2 * (univ.filter fun i => g i = b).card) →
      k ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (D : Finset I) (S : Finset (I × Bool))
    (hs : ∀ P ∈ ({S, Sᶜ} : Finset (Finset (I × Bool))),
      (∀ i, portDegree C P (i, false) + portDegree C P (i, true) = 2) ∧
      (∀ j, (portDegree C ((P \ T) ∪ Y) j : ZMod 2) = if j.1 ∈ D then 0 else 1) ∧
      (∀ g : I → Bool, (∀ j ∈ (P \ T) ∪ Y, g j.1 = g (C j).1) →
        ∀ j ∈ P ∪ T, g j.1 = g (C j).1))
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤
      (∑ i, line c (L i)) + (∑ i ∈ D, line c (L i)) +
      (∑ j ∈ Y, c (portCity r L j) (portCity r L (C j))) +
      (1 / 2 + 2 / (k : ℝ)) * ∑ j ∈ Tᶜ, c (portCity r L j) (portCity r L (C j)) := by
  let tag := fun j => (j.1, (C j).1)
  let link := fun j => (portCity r L j, portCity r L (C j))
  let w := fun j => c (link j).1 (link j).2
  have hw : ∀ j, 0 ≤ w j := fun _ => hn _ _
  have hloc (j) : (link j).1 ∈ L (tag j).1 ∧ (link j).2 ∈ L (tag j).2 :=
    ⟨portCity_mem r L hL j, portCity_mem r L hL (C j)⟩
  have hall : Connected tag univ := by
    intro g hg i j
    by_contra hij
    have h := h4 g ⟨i, j, hij⟩
    have he (a : I × Bool) : g a.1 = g (C a).1 := hg a (mem_univ a)
    rw [filter_eq_empty_iff.mpr (fun j _ hj => hj (he j)), card_empty] at h
    omega
  obtain ⟨a, l, hl, hmin⟩ := DirectedGap.tour_minimum c
  refine ⟨a, l, hl, ?_⟩
  have hbound (P : Finset (I × Bool)) (hp : P ∈ ({S, Sᶜ} : Finset (Finset (I × Bool)))) :
      pathCost c a l a ≤ (∑ i, line c (L i)) + (∑ i ∈ D, line c (L i)) +
        (∑ j ∈ Y, w j) + (∑ j ∈ P \ T, w j) + 4 / (k : ℝ) * ∑ j ∈ Pᶜ \ T, w j := by
    have hp' : Pᶜ ∈ ({S, Sᶜ} : Finset (Finset (I × Bool))) := by
      simp only [mem_insert, mem_singleton] at hp ⊢
      rcases hp with rfl | rfl <;> simp
    let X := (P \ T) ∪ Y
    have hcut' := cut_fee tag w (P ∪ T) k hk hw (fun g hg hclosed =>
      hcut g hg (fun j hj => hclosed j (mem_union_right _ hj))
        (factor_cut C P (hs Pᶜ hp').1 g (fun j hj => hclosed j (mem_union_left _ hj))))
    obtain ⟨F, hconn, hsum⟩ := fee_attained (X := P ∪ T) (w := w) hall
    have hsmall : fee tag w X ≤ fee tag w (P ∪ T) := by
      rw [hsum]
      apply fee_le hall
      intro g hg
      apply hconn
      intro j hj
      rcases mem_union.mp hj with ht' | hf
      · exact (hs P hp).2.2 g (fun e he => hg e (mem_union_left _ he)) j ht'
      · exact hg j (mem_union_right _ hf)
    rw [show (P ∪ T)ᶜ = Pᶜ \ T by ext; simp] at hcut'
    have hfee : 2 * fee tag w X ≤ 4 / (k : ℝ) * ∑ j ∈ Pᶜ \ T, w j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (show (0 : ℝ) < k by exact_mod_cast hk)]
      have hmul := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg k)
      linarith only [hcut', hmul]
    have hwalk := walk_bound c hc h0 ht r L hcover hL tag link hloc hall _ hmin Dᶜ X
      (fun f => factor_parity C X D (hs P hp).2.1 (f ∘ portCity r L))
    rw [compl_compl] at hwalk
    have hd : Disjoint (P \ T) Y :=
      disjoint_left.mpr fun _ he hy' => (mem_sdiff.mp he).2 (hy hy')
    have heq : (∑ j ∈ X, w j) = (∑ j ∈ P \ T, w j) + (∑ j ∈ Y, w j) :=
      sum_union hd
    have hh := hwalk.trans (add_le_add_left hfee _)
    rw [heq] at hh
    linarith only [hh]
  have h₁ := hbound S (by simp)
  have h₂ := hbound Sᶜ (by simp)
  rw [compl_compl] at h₂
  change _ ≤ _ + (∑ j ∈ Y, w j) + _ * ∑ j ∈ Tᶜ, w j
  have hpart : (∑ j ∈ Tᶜ, w j) = (∑ j ∈ S \ T, w j) + ∑ j ∈ Sᶜ \ T, w j := by
    have hd : Disjoint (S \ T) (Sᶜ \ T) :=
      disjoint_left.mpr fun _ h h' => mem_compl.mp (mem_sdiff.mp h').1 (mem_sdiff.mp h).1
    rw [← sum_union hd, show S \ T ∪ Sᶜ \ T = Tᶜ by ext; simp; tauto]
  rw [hpart]
  rw [show 4 / (k : ℝ) = 2 * (2 / k) by ring] at h₁ h₂
  linarith only [h₁, h₂]

#print axioms complementary_tour

end
end RailBridge
