import LinearParity
import RoleTable
import TourGauge

/-!
# Exact integral and fractional values of the role metric

Each tour or fractional solution counts each potential two times.
The remaining difference depends on the minimum number of incorrect equations.
-/

namespace XorTour
open XorExpansion TripleMetric TSPRealTours Finset StandardSA SelectedCutTours
noncomputable section

variable {n r : ℕ} (P : Ports n) (b : Eqn n → Bool)

def floorPrice (n : ℕ) : ℝ :=
  512 * (32 * (Fintype.card (City (Node n)):ℝ)) + 2 * ∑ u : City (Node n), (potential u : ℝ)

def optimumPrice (b : Eqn n → Bool) : ℝ :=
  floorPrice n + 512 * ((univ.filter fun i => b i = true).card : ℝ)

theorem ratio [NeZero n] (hw : n ≤ (univ.filter fun i => b i = true).card) :
    0 < floorPrice n ∧ (1 + 1/340000) * floorPrice n ≤ optimumPrice b := by
  have hsum : ∑ u : City (Node n), (potential u:ℝ) ≤
      Fintype.card (City (Node n)) * (128:ℝ) := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (univ : Finset (City (Node n)))
      (fun u => (potential u:ℝ)) (128:ℝ) (fun u _ => by dsimp only; exact_mod_cast potential_le u)
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hl := Nat.cast_le (α := ℝ) |>.mpr hw
  simp only [optimumPrice,floorPrice,city_card,Nat.cast_mul,Nat.cast_ofNat] at hsum ⊢
  constructor
  · positivity
  · linarith

theorem table_optimal [NeZero n]
    (hmin : ∀ ω, (univ.filter fun i => b i = true).card ≤
      (univ.filter fun i => parity P ω i ≠ b i).card) (a : City (Node n)) :
    let c := fun u v => (table P b u v : ℝ)
    ∃ l, IsTour a l ∧ pathCost c a l a = optimumPrice b ∧
      (∀ u v, (u,v) ∈ arcs a l a ↔
        OrderedCycle.next (OrderedCycle.tripleKey (key P (fun _ => false) (fun _ => false))) u v) ∧
      ∀ a' l', IsTour a' l' → optimumPrice b ≤ pathCost c a' l' a' := by
  intro c
  obtain ⟨l,ht,hval,harcs,hlo⟩ := price_optimal P b hmin a
  have hscale := @TourGauge.tour (City (Node n)) _
    ((by decide : 2 ≤ 3).trans city_size) (fun u v => (price P b u v:ℝ))
    c (fun i => (potential i:ℝ)) 512 (table_charge P b)
  refine ⟨l,ht,?_,harcs,?_⟩
  · rw [hscale ht,hval]
    unfold optimumPrice floorPrice
    ring
  · intro a' l' h
    rw [hscale h]
    unfold optimumPrice floorPrice
    linarith [hlo a' l' h]

section
variable [LinearOrder (City (Node n))]

private theorem scaled_gauge {s : ℕ} {z : Finset (Edge (City (Node n))) → ℝ}
    (hz : Feasible s z) :
    objective (fun u v => (table P b u v : ℝ)) (projection z) =
      512 * objective (fun u v => (price P b u v : ℝ)) (projection z) +
        2 * ∑ i : City (Node n), (potential i : ℝ) :=
  TourGauge.fractional _ _ _ _ (table_charge P b) hz

private theorem sa_floor {s : ℕ} {z : Finset (Edge (City (Node n))) → ℝ}
    (hz : Feasible s z) :
    floorPrice n ≤ objective (fun u v => (table P b u v : ℝ)) (projection z) := by
  have hcost (u v : City (Node n)) (h : u ≠ v) : 1 ≤ (price P b u v:ℝ)/32 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<32),one_mul]
    exact_mod_cast price_ge P b h
  have h := GraphHierarchy.lower _ hcost hz
  have hscale := TourGauge.fractional (fun u v => (price P b u v:ℝ)/32)
    (fun u v => (price P b u v:ℝ)) (fun _ => 0) 32 (fun _ _ _ => by ring) hz
  rw [scaled_gauge _ _ hz,hscale,sum_const_zero]
  unfold floorPrice
  linarith

theorem table_minima (hr : 1 ≤ r) {y : Finset (Edge (City (Node n))) → ℝ}
    (hy : StandardSOS.Feasible r y)
    (hzero : ∀ e : Edge (City (Node n)), ¬ unit (Arc P b) e.1.1 e.1.2 → y {e} = 0) :
    let c := fun u v => (table P b u v:ℝ)
    IsLeast {z : ℝ | ∃ w, StandardSOS.Feasible r w ∧ objective c (projection w) = z} (floorPrice n) ∧
    IsLeast {z : ℝ | ∃ w, Feasible (r-1) w ∧ objective c (projection w) = z} (floorPrice n) := by
  intro c
  obtain ⟨z,hz,hp⟩ := StandardSOS.exists_sa hr hy
  have hmax := GraphHierarchy.price_le hr hy (fun u v => (price P b u v:ℝ))
    (fun i j => congrArg Nat.cast (price_symm P b i j)) 32 (fun e he => by
      have h : unit (Arc P b) e.1.1 e.1.2 := not_not.mp (fun hn => he (hzero e hn))
      simp [price,ne_of_lt e.2,charge,h])
  have hval : objective c (projection z) = floorPrice n := by
    apply le_antisymm _ (sa_floor P b hz)
    dsimp only [c]
    rw [scaled_gauge P b hz,hp]
    unfold floorPrice
    linarith
  refine ⟨⟨⟨_,hy,by rw [← hp,hval]⟩,?_⟩,⟨⟨_,hz,hval⟩,?_⟩⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨q,hq,hproj⟩ := StandardSOS.exists_sa hr hw
    rw [← hproj]
    exact sa_floor P b hq
  · rintro _ ⟨w,hw,rfl⟩
    exact sa_floor P b hw

end
#print axioms ratio
#print axioms table_optimal
#print axioms table_minima
end
end XorTour
