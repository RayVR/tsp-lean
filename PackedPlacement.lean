import PackedDegree
import CyclicPositions
import TripleOrder

/-!
# Finite placements for packed keys

The packed rank gives a finite slot for each triple city.
-/

namespace DoubleOrder

open XorTour XorExpansion

noncomputable section

/-- A finite position and one of its three ports. -/
abbrev Slot (n : ℕ) := Fin (Fintype.card (Point n)) × Fin 3

/-- The natural index of a finite slot. -/
def index {n : ℕ} (s : Slot n) : ℕ := 3 * s.1.val + s.2.val

private def pointPlacement {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (x : Var n → Bool) : Point n ≃ Fin (Fintype.card (Point n)) := by
  let f : Point n → Fin (Fintype.card (Point n)) := fun u ↦
    ⟨OrderedCycle.beforeCount (packed P b x) u,
      OrderedCycle.beforeCount_lt (packed P b x) u⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply OrderedCycle.beforeCount_injective (packed P b x) (packed_inj P b x)
    exact congrArg Fin.val huv
  have hbijection : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, (Fintype.card_fin _).symm⟩
  exact Equiv.ofBijective f hbijection

/-- The packed rank and the port give a finite placement of each triple city. -/
def placement {n : ℕ} (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) :
    TripleMetric.City (Point n) ≃ Slot n :=
  (pointPlacement P b x).prodCongr (Equiv.refl (Fin 3))

@[simp] theorem placement_apply {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (x : Var n → Bool) (u : TripleMetric.City (Point n)) :
    placement P b x u =
      (⟨OrderedCycle.beforeCount (packed P b x) u.1,
        OrderedCycle.beforeCount_lt (packed P b x) u.1⟩, u.2) := rfl

/-- Different slots have different natural indices. -/
theorem index_injective {n : ℕ} : Function.Injective (index (n := n)) := by
  intro s t h
  apply Prod.ext
  · apply Fin.ext
    dsimp only [index] at h
    omega
  · apply Fin.ext
    dsimp only [index] at h
    omega

/-- Each placement indicator has the packed position degree. -/
theorem placement_degree {n : ℕ} (P : Ports n) (b : Eqn n → Bool)
    (u : TripleMetric.City (Point n)) (j : Slot n) :
    (fun x => if placement P b x u = j then (1 : ℝ) else 0) ∈
      XorCharacters.degreeSpace 5365 := by
  classical
  by_cases hj : u.2 = j.2
  · have hp := position_degree P b u.1 j.1.val
    convert hp using 1
    funext x
    have heq : placement P b x u = j ↔
        OrderedCycle.beforeCount (packed P b x) u.1 = j.1.val := by
      constructor
      · intro he
        exact congrArg (fun s => s.1.val) he
      · intro he
        apply Prod.ext
        · exact Fin.ext he
        · exact hj
    exact if_congr heq rfl rfl
  · have hzero : (fun x => if placement P b x u = j then (1 : ℝ) else 0) = 0 := by
      funext x
      rw [if_neg]
      · rfl
      · intro he
        exact hj (congrArg Prod.snd he)
    rw [hzero]
    exact (XorCharacters.degreeSpace 5365).zero_mem

/-- The finite placement and the packed triple key give the same cyclic successor. -/
theorem placement_next {n : ℕ} [NeZero n] (P : Ports n) (b : Eqn n → Bool)
    (x : Var n → Bool) (u v : TripleMetric.City (Point n)) :
    OrderedCycle.next (fun w => index (placement P b x w)) u v ↔
      OrderedCycle.next (OrderedCycle.tripleKey (packed P b x)) u v := by
  let f := packed P b x
  have hf : Function.Injective f := packed_inj P b x
  have hlt (a c : TripleMetric.City (Point n)) :
      OrderedCycle.tripleKey f a < OrderedCycle.tripleKey f c ↔
        OrderedCycle.tripleKey (OrderedCycle.beforeCount f) a <
          OrderedCycle.tripleKey (OrderedCycle.beforeCount f) c := by
    simp only [OrderedCycle.tripleKey]
    have hac := OrderedCycle.lt_iff_beforeCount_lt f a.1 c.1
    rcases lt_trichotomy (f a.1) (f c.1) with h | h | h
    · have h' := hac.mp h
      constructor <;> intro <;> omega
    · have hac' : a.1 = c.1 := hf h
      simp only [hac']
      constructor <;> intro <;> omega
    · have h' := (OrderedCycle.lt_iff_beforeCount_lt f c.1 a.1).mp h
      constructor <;> intro <;> omega
  have hbetween (a c e : TripleMetric.City (Point n)) :
      OrderedCycle.Between (OrderedCycle.tripleKey f a)
          (OrderedCycle.tripleKey f c) (OrderedCycle.tripleKey f e) ↔
        OrderedCycle.Between (OrderedCycle.tripleKey (OrderedCycle.beforeCount f) a)
          (OrderedCycle.tripleKey (OrderedCycle.beforeCount f) c)
          (OrderedCycle.tripleKey (OrderedCycle.beforeCount f) e) := by
    simp only [OrderedCycle.Between, hlt]
  change OrderedCycle.next (OrderedCycle.tripleKey (OrderedCycle.beforeCount f)) u v ↔
    OrderedCycle.next (OrderedCycle.tripleKey f) u v
  constructor
  · rintro ⟨huv, hn⟩
    exact ⟨huv, fun w hw => hn w ((hbetween u w v).mp hw)⟩
  · rintro ⟨huv, hn⟩
    exact ⟨huv, fun w hw => hn w ((hbetween u w v).mpr hw)⟩

#print axioms index_injective
#print axioms placement_degree
#print axioms placement_next

end

end DoubleOrder
