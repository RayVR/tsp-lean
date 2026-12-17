import PartitionClosure
import PartitionBounds
import TwoPartitions
import MetricDomino
import LargeParts

/-!
# Sharp metric strength of all half-integral cuts

One point with degree two satisfies the full family.
Its cost is 10/9 of the initial cost or less for each symmetric metric.
The six-city comb attains this factor.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

private theorem odd_even_pair (hx : SubtourFeasible x)
    (P Q : Finpartition (univ : Finset V)) (H : V → ℕ)
    (hp : 3 ≤ P.parts.card) (hq : 3 ≤ Q.parts.card)
    (hne : P ≠ Q) (hc : Compatible P Q) (ho : Odd P.parts.card) (he : Even Q.parts.card) :
    (cells {P,Q} : ℝ) + 1 ≤ objective (rounded (changes {P,Q}) H) x := by
  obtain ⟨a,b,h⟩ := hc
  have hh := Domino.two_lower hx (label P) (label Q) H (label_surjective P) (label_surjective Q)
    (by simpa using hp) (by simpa using hq) (by simpa using ho) (by simpa using he) a b h
  unfold rounded changes
  simpa [cells,hne] using hh

theorem two_partitions (hx : SubtourFeasible x)
    (s : Finset (Finpartition (univ : Finset V))) (H : V → ℕ)
    (hn : ∀ P ∈ s, 3 ≤ P.parts.card)
    (hc : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Compatible P Q)
    (ho : Odd (cells s)) (hs : s.card = 2) :
    (cells s : ℝ) + 1 ≤ objective (rounded (changes s) H) x := by
  obtain ⟨P,Q,hne,rfl⟩ := card_eq_two.mp hs
  have hp := hn P (by simp)
  have hq := hn Q (by simp)
  have h := hc P (by simp) Q (by simp) hne
  simp only [cells,sum_pair hne,Nat.odd_iff] at ho
  by_cases he : Even Q.parts.card
  · exact odd_even_pair hx P Q H hp hq hne h (by
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff]
      omega) he
  rw [pair_comm P Q]
  rw [Nat.even_iff] at he
  exact odd_even_pair hx Q P H hq hp (Ne.symm hne) h.symm
    (by rw [Nat.odd_iff]; omega) (by rw [Nat.even_iff]; omega)

private theorem of_many (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (hb : ∀ (s : Finset (Finpartition (univ : Finset V))) (H : V → ℕ),
      (∀ P ∈ s, 3 ≤ P.parts.card) → (∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Compatible P Q) →
      3 ≤ s.card → (cells s : ℝ) + 1 ≤ objective (rounded (changes s) H) x) :
    Feasible x := by
  apply (partition_iff hx hn).mpr
  intro s H hs hc ho
  by_cases h3 : 3 ≤ s.card
  · exact hb s H hs hc h3
  by_cases h2 : s.card = 2
  · exact two_partitions hx s H hs hc ho h2
  by_cases h1 : s.card = 1
  · obtain ⟨P,rfl⟩ := card_eq_one.mp h1
    exact one_partition hx P H (hs P (by simp)) ho
  have hz := card_eq_zero.mp (by omega : s.card = 0)
  simp [cells,hz] at ho

theorem of_oriented (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (hb : ∀ {J : Type} [Fintype J] {S : J → Finset V} {u : J → ℝ} {C d : V → V → ℝ},
      OrientedBound S u C d → (1+1/9)*(∑ i, u i) ≤ objective d x) :
    Feasible x :=
  of_many hx hn (fun s H hs hc => many_partitions s H hs hc hb)

/-- A cut weight of 8/3 on each large cut implies all half-integral cuts. -/
theorem of_large (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (hl : ∀ S : Finset V, large S → 8/3 ≤ cutWeight x S) : Feasible x :=
  of_many hx hn (large_parts hx hl)

theorem metric (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ y, Feasible y ∧ ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      (∀ a b d, c a d ≤ c a b + c b d) → objective c y ≤ 10/9 * objective c x := by
  obtain ⟨y,hy,hc,hb⟩ := oriented_mixture hx hn (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num)
  rw [show (10:ℝ)/9 = 1+1/9 by norm_num]
  exact ⟨y,of_oriented hy hn hb,hc⟩

theorem sharp :
    let c := sharpCost (I := Fin 3)
    IsLPOptimum c CombGap.point ∧ objective c CombGap.point = 9 ∧
    IsLeast {p : ℝ | ∃ y, Feasible y ∧ objective c y = p} 10 := by
  obtain ⟨hx,he,_,hl⟩ := Domino.sharp
  have hs := (sharp_metric (I := Fin 3)).2.2
  have lower {y : Fin 3 × Bool → Fin 3 × Bool → ℝ} (hy : Feasible y) :
      10 ≤ objective sharpCost y := hl ⟨y,hy.domino (by decide),rfl⟩
  refine ⟨hx,he,?_,?_⟩
  · obtain ⟨y,hy,hc⟩ := metric hx.1 (by decide)
    have hh := hc _ hs.1 hs.2
    rw [he] at hh
    exact ⟨y,hy,by linarith [lower hy]⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact lower hy

#print axioms two_partitions
#print axioms of_oriented
#print axioms of_large
#print axioms metric
#print axioms sharp
end
end HalfCuts
