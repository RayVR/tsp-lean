import ParityTours
import SupportPrice
import TripleGraphic
import DirectedPrice

/-!
# A constant ratio at linear order for the symmetric tour problem

One graph gives two metrics. The first has costs one and two.
The second uses graph distances. The tour lower bound and the exact relaxation values hold for each metric.
-/

namespace XorTour
open XorExpansion XorCharacters TripleMetric TSPRealTours Finset StandardSA
noncomputable section

variable {n d : ℕ} [NeZero n]

/-- The same system gives a cheap square witness at each order. -/
theorem support_gap [LinearOrder (City (Node n))]
    (hd : 1 ≤ d) (hsize : 2^65*(8*(15*d)) ≤ n) :
    ∃ (P : Ports n) (b : Eqn n → Bool),
      n ≤ (univ.filter fun i => b i = true).card ∧
      (∀ ω, (univ.filter fun i => b i = true).card ≤
        (univ.filter fun i => parity P ω i ≠ b i).card) ∧
      (graph (Arc P b)).Connected ∧
      ∀ r, 1 ≤ r → r ≤ d → ∃ y : Finset (Edge (City (Node n))) → ℝ,
        StandardSOS.Feasible r y ∧
        ∀ e : Edge (City (Node n)), ¬ unit (Arc P b) e.1.1 e.1.2 → y {e} = 0 := by
  obtain ⟨P,b,μ,hweight,hmin,hn,hpos,hz⟩ := parity_gap (by omega : 3 ≤ 15*d) hsize
  have hs (r : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) :
      ∃ y : Finset (Edge (City (Node n))) → ℝ, StandardSOS.Feasible r y ∧
        ∀ e : Edge (City (Node n)), ¬ unit (Arc P b) e.1.1 e.1.2 → y {e} = 0 :=
    ⟨_,path_moments P b μ hn hpos hr (by omega),edge_zero hz (by omega) hr⟩
  obtain ⟨y,hy,hy0⟩ := hs d hd le_rfl
  exact ⟨P,b,hweight,hmin,connected_of_sos _ node_size hd hy hy0,hs⟩

/-- The ratio of the tour minimum to the relaxation minimum has lower bound 1 + 1/334176. -/
theorem linear_gap [LinearOrder (City (Node n))]
    (hd : 1 ≤ d) (hsize : 2^65*(8*(15*d)) ≤ n) :
    let N := Fintype.card (City (Node n))
    N = 10443*n ∧ ∃ (P : Ports n) (b : Eqn n → Bool),
      (graph (Arc P b)).Connected ∧
      ∀ c ∈ ({cost (Arc P b), GraphicTour.distance (graph (Arc P b))} :
        Set (City (Node n) → City (Node n) → ℝ)),
      (∃ C, IsLeast {z : ℝ | ∃ a l, IsTour a l ∧ pathCost c a l a = z} C ∧
        (1+1/334176) * (N:ℝ) ≤ C) ∧
      ∀ r, 1 ≤ r → r ≤ d →
        IsLeast {z : ℝ | ∃ w, StandardSOS.Feasible r w ∧ objective c (projection w) = z} (N:ℝ) ∧
        IsLeast {z : ℝ | ∃ y, Feasible (r-1) y ∧ objective c (projection y) = z} (N:ℝ) := by
  intro N
  obtain ⟨P,b,hweight,hmin,hg,hsol⟩ := support_gap hd hsize
  refine ⟨city_card n,P,b,hg,?_⟩
  intro c hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  have hl (i j : City (Node n)) : cost (Arc P b) i j ≤ c i j := by
    rcases hc with rfl|rfl
    · exact le_rfl
    · exact cost_le_distance hg i j
  have hs (i j : City (Node n)) : c i j = c j i := by
    rcases hc with rfl|rfl
    · exact cost_symm _ i j
    · exact congrArg Nat.cast (SimpleGraph.dist_comm)
  constructor
  · letI : Nonempty (City (Node n)) := Fintype.card_pos_iff.mp (by
      have h : 3 ≤ Fintype.card (City (Node n)) := city_size
      omega)
    obtain ⟨a,l,ht,hbest⟩ := DirectedGap.tour_minimum c
    refine ⟨_,⟨⟨a,l,ht,rfl⟩,?_⟩,?_⟩
    · rintro _ ⟨u,w,hw,rfl⟩
      exact hbest u w hw
    · have h₁ := tour_penalty (fun ω => hweight.trans (hmin ω)) ht
      have h₂ : pathCost (cost (Arc P b)) a l a ≤ pathCost c a l a := by
        rcases hc with rfl|rfl
        · exact le_rfl
        · exact pathCost_le_distance hg a a l
      dsimp only [N]
      rw [city_card] at h₁ ⊢
      push_cast at h₁ ⊢
      linarith
  · intro r hr hrd
    obtain ⟨y,hy,he⟩ := hsol r hr hrd
    refine (GraphHierarchy.exact_on_support hr hy c hs
      (fun i j h => (cost_pos _ h).trans (hl i j)) ?_).2
    intro e h
    have hu : unit (Arc P b) e.1.1 e.1.2 := by
      by_contra h'
      exact h (he e h')
    rcases hc with rfl|rfl
    · exact (cost_eq_one_iff _).mpr ⟨ne_of_lt e.2,hu⟩
    · exact distance_eq_one hu

#print axioms support_gap
#print axioms linear_gap
end
end XorTour
