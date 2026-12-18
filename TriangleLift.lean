import TriangleExtension

/-!
# A three-layer triangle extension

Three local cycle changes add one city while they preserve the combined edge counts.
-/

namespace FractionalCuts

open Equiv Finset Set TourCertificate

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Extend three Hamilton cycles through one new city with exact combined edge counts. -/
theorem triangle_lift {P : Fin 3 → Equiv.Perm V} {a c x y u w : V}
    (hn : 3 ≤ Fintype.card V) (hP : ∀ s, (P s).IsCycleOn Set.univ)
    (hac : a ≠ c) (hax : P 0 a = x) (hcy : P 0 c = y)
    (hxc : x ≠ c) (hya : y ≠ a)
    (hau : permEdge (P 1) a u = 1) (hcw : permEdge (P 2) c w = 1) :
    ∃ Q : Fin 3 → Equiv.Perm (Option V),
      (∀ s, (Q s).IsCycleOn Set.univ) ∧
      (∀ i j, (∑ s, permEdge (Q s) (some i) (some j)) + edgeUse i j a x +
          edgeUse i j a u + edgeUse i j c y + edgeUse i j c w =
        (∑ s, permEdge (P s) i j) + edgeUse i j a c) ∧
      ∀ i, (∑ s, permEdge (Q s) none (some i)) =
        (if i = a then 1 else 0) + (if i = c then 1 else 0) +
        (if i = x then 1 else 0) + (if i = u then 1 else 0) +
        (if i = y then 1 else 0) + (if i = w then 1 else 0) := by
  obtain ⟨Q0, hQ0, hQ0old, hQ0new⟩ :=
    triangle_extension (hP 0) hac hax hcy hxc hya
  let Q1 := subdivideArc (P 1) a u
  let Q2 := subdivideArc (P 2) c w
  have hQ1 : Q1.IsCycleOn Set.univ := subdivideArc_isCycleOn hn (hP 1) hau
  have hQ2 : Q2.IsCycleOn Set.univ := subdivideArc_isCycleOn hn (hP 2) hcw
  let Q : Fin 3 → Equiv.Perm (Option V) := ![Q0, Q1, Q2]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro s
    fin_cases s
    · exact hQ0
    · exact hQ1
    · exact hQ2
  · intro i j
    have h0 := hQ0old i j
    have h1 := subdivideArc_old_edges hau i j
    have h2 := subdivideArc_old_edges hcw i j
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change permEdge Q0 (some i) (some j) + permEdge Q1 (some i) (some j) +
        permEdge Q2 (some i) (some j) + edgeUse i j a x + edgeUse i j a u +
        edgeUse i j c y + edgeUse i j c w =
      permEdge (P 0) i j + permEdge (P 1) i j + permEdge (P 2) i j + edgeUse i j a c
    change permEdge Q1 (some i) (some j) + edgeUse i j a u = permEdge (P 1) i j at h1
    change permEdge Q2 (some i) (some j) + edgeUse i j c w = permEdge (P 2) i j at h2
    omega
  · intro i
    have h0 := hQ0new i
    have h1 := subdivideArc_new_edges hau i
    have h2 := subdivideArc_new_edges hcw i
    rw [Fin.sum_univ_three]
    change permEdge Q0 none (some i) + permEdge Q1 none (some i) +
        permEdge Q2 none (some i) = _
    change permEdge Q1 none (some i) =
      (if i = a then 1 else 0) + (if i = u then 1 else 0) at h1
    change permEdge Q2 none (some i) =
      (if i = c then 1 else 0) + (if i = w then 1 else 0) at h2
    omega

#print axioms triangle_lift

end FractionalCuts
