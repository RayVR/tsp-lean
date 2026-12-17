import CompatiblePartitions
import DominoCertificate
import SingleDomino
import OrientedMix

/-!
# Bounds for compatible partition prices

The sum of the numbers of parts gives the full weight of
an oriented certificate. Three or more partitions with three or
more parts each give a minimum weight of nine.
-/

namespace HalfCuts
open Finset Domino FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem partition_gain (s : Finset (Finpartition (univ : Finset V))) (H : V → ℕ)
    (hn : ∀ P ∈ s, 3 ≤ P.parts.card)
    (hc : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Compatible P Q)
    {r : ℝ}
    (hb : ∀ {J : Type} [Fintype J] {S : J → Finset V} {u : J → ℝ} {C d : V → V → ℝ},
      OrientedBound S u C d → (1+r)*(∑ i, u i) ≤ objective d x) :
    (1+r)*(cells s : ℝ) ≤ objective (rounded (changes s) H) x := by
  obtain ⟨I,hI,A,w,R,hw,he⟩ := partition_certificate (K := fun P : Finpartition (univ : Finset V) => ↥P.parts)
    s label H (fun P _ => label_surjective P)
    (fun P hP => by simpa using hn P hP)
    (fun P hP Q hQ hne => (hc P hP Q hQ hne).no_common)
  have h := hb hw
  rw [he] at h
  simpa only [Fintype.card_coe,cells,rounded,changes] using h

theorem many_partitions
    (s : Finset (Finpartition (univ : Finset V))) (H : V → ℕ)
    (hn : ∀ P ∈ s, 3 ≤ P.parts.card)
    (hc : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Compatible P Q)
    (hb : ∀ {J : Type} [Fintype J] {S : J → Finset V} {u : J → ℝ} {C d : V → V → ℝ},
      OrientedBound S u C d → (1+1/9)*(∑ i, u i) ≤ objective d x)
    (h3 : 3 ≤ s.card) :
    (cells s : ℝ) + 1 ≤ objective (rounded (changes s) H) x := by
  have hh : 9 ≤ cells s := by
    have hl : s.card * 3 ≤ cells s := by simpa [cells] using sum_le_sum hn
    omega
  have hh' : (9:ℝ) ≤ cells s := by exact_mod_cast hh
  linarith [partition_gain s H hn hc (r := 1/9) hb]

theorem one_partition (hx : SubtourFeasible x)
    (P : Finpartition (univ : Finset V)) (H : V → ℕ)
    (hp : 3 ≤ P.parts.card) (ho : Odd (cells {P})) :
    (cells {P} : ℝ) + 1 ≤ objective (rounded (changes {P}) H) x := by
  simp only [cells,sum_singleton] at ho
  have h := one_lower hx (label P) H (label_surjective P) (by simpa using hp)
    (by simpa using ho)
  simpa only [cells,sum_singleton,Fintype.card_coe,rounded,changes] using h

#print axioms partition_gain
#print axioms many_partitions
#print axioms one_partition
end
end HalfCuts
