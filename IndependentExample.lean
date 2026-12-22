import IndependentTriple
import MarkedAtoms

/-!
# An independent disconnected color triple

A marked triple on the complete bipartite graph with four vertices on each side
has independent component labels. One class has two cycles and no isolated vertex.
-/

namespace RailBridge.Paired.IndependentExample

open Finset RailBridge
noncomputable section

abbrev City := Fin 8
abbrev Edge := Fin 16

def graph : Edge → City × City := ![
  (0, 4), (0, 5), (0, 6), (0, 7),
  (1, 4), (1, 5), (1, 6), (1, 7),
  (2, 4), (2, 5), (2, 6), (2, 7),
  (3, 4), (3, 5), (3, 6), (3, 7)]

def rows : Fin 3 → Edge → Bool := ![
  ![false, false, true, true, false, false, true, true,
    false, false, false, false, false, false, false, false],
  ![false, true, false, true, true, false, true, false,
    false, true, false, true, true, false, true, false],
  ![false, true, true, false, true, false, false, true,
    false, true, false, true, true, false, true, false]]

def markA : City → Edge := ![0, 4, 8, 12, 0, 1, 2, 3]

def markB : City → Edge := ![1, 5, 9, 13, 4, 5, 6, 7]

private theorem labels :
    Separates graph (fun j : Fin 3 × Bool => color (rows j.1) j.2)
      (fun (_ : Unit) _ => (1 : ZMod 2)) := by
  intro L hL hsum
  have hE (i : Fin 3) (e : Edge) :
      L (i, rows i e) (graph e).1 = L (i, rows i e) (graph e).2 :=
    hL (i, rows i e) e (by simp [color])
  have hsum' (v : City) :
      L (0, false) v + L (0, true) v + L (1, false) v +
        L (1, true) v + L (2, false) v + L (2, true) v =
      L (0, false) 0 + L (0, true) 0 + L (1, false) 0 +
        L (1, true) 0 + L (2, false) 0 + L (2, true) 0 := by
    have h := hsum () v 0
    simp only [one_mul, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool] at h
    linear_combination h
  have h0f : ∀ v, L (0, false) v = L (0, false) 0 := by
    intro v
    fin_cases v
    · rfl
    · exact (hE 0 4).trans (hE 0 0).symm
    · exact (hE 0 8).trans (hE 0 0).symm
    · exact (hE 0 12).trans (hE 0 0).symm
    · exact (hE 0 0).symm
    · exact (hE 0 1).symm
    · exact (hE 0 10).symm.trans ((hE 0 8).trans (hE 0 0).symm)
    · exact (hE 0 11).symm.trans ((hE 0 8).trans (hE 0 0).symm)
  have h2f : ∀ v, L (2, false) v = L (2, false) 0 := by
    intro v
    fin_cases v
    · rfl
    · exact (hE 2 6).trans ((hE 2 10).symm.trans ((hE 2 8).trans (hE 2 0).symm))
    · exact (hE 2 8).trans (hE 2 0).symm
    · exact (hE 2 13).trans ((hE 2 5).symm.trans ((hE 2 6).trans
        ((hE 2 10).symm.trans ((hE 2 8).trans (hE 2 0).symm))))
    · exact (hE 2 0).symm
    · exact (hE 2 5).symm.trans ((hE 2 6).trans
        ((hE 2 10).symm.trans ((hE 2 8).trans (hE 2 0).symm)))
    · exact (hE 2 10).symm.trans ((hE 2 8).trans (hE 2 0).symm)
    · exact (hE 2 3).symm
  have h2t : ∀ v, L (2, true) v = L (2, true) 0 := by
    intro v
    fin_cases v
    · rfl
    · exact (hE 2 7).trans ((hE 2 11).symm.trans ((hE 2 9).trans (hE 2 1).symm))
    · exact (hE 2 9).trans (hE 2 1).symm
    · exact (hE 2 12).trans ((hE 2 4).symm.trans ((hE 2 7).trans
        ((hE 2 11).symm.trans ((hE 2 9).trans (hE 2 1).symm))))
    · exact (hE 2 4).symm.trans ((hE 2 7).trans
        ((hE 2 11).symm.trans ((hE 2 9).trans (hE 2 1).symm)))
    · exact (hE 2 1).symm
    · exact (hE 2 2).symm
    · exact (hE 2 11).symm.trans ((hE 2 9).trans (hE 2 1).symm)
  have ha1 : L (0, true) 1 = L (0, true) 0 := (hE 0 6).trans (hE 0 2).symm
  have ha6 : L (0, true) 6 = L (0, true) 0 := (hE 0 2).symm
  have ha7 : L (0, true) 7 = L (0, true) 0 := (hE 0 3).symm
  have hb2 : L (1, false) 2 = L (1, false) 0 := (hE 1 8).trans (hE 1 0).symm
  have hb4 : L (1, false) 4 = L (1, false) 0 := (hE 1 0).symm
  have hb6 : L (1, false) 6 = L (1, false) 0 := (hE 1 2).symm
  have hb3 : L (1, false) 3 = L (1, false) 1 := (hE 1 13).trans (hE 1 5).symm
  have hb5 : L (1, false) 5 = L (1, false) 1 := (hE 1 5).symm
  have hb7 : L (1, false) 7 = L (1, false) 1 := (hE 1 7).symm
  have hc2 : L (1, true) 2 = L (1, true) 0 := (hE 1 9).trans (hE 1 1).symm
  have hc5 : L (1, true) 5 = L (1, true) 0 := (hE 1 1).symm
  have hc7 : L (1, true) 7 = L (1, true) 0 := (hE 1 3).symm
  have hc3 : L (1, true) 3 = L (1, true) 1 := (hE 1 12).trans (hE 1 4).symm
  have hc4 : L (1, true) 4 = L (1, true) 1 := (hE 1 4).symm
  have hc6 : L (1, true) 6 = L (1, true) 1 := (hE 1 6).symm
  have hc6' : L (1, true) 6 = L (1, true) 0 := by
    have h := hsum' 6
    rw [h0f 6, h2f 6, h2t 6, ha6, hb6] at h
    linear_combination h
  have hb7' : L (1, false) 7 = L (1, false) 0 := by
    have h := hsum' 7
    rw [h0f 7, h2f 7, h2t 7, ha7, hc7] at h
    linear_combination h
  have hb1 : L (1, false) 1 = L (1, false) 0 := hb7.symm.trans hb7'
  have hc1 : L (1, true) 1 = L (1, true) 0 := hc6.symm.trans hc6'
  have ha2 : L (0, true) 2 = L (0, true) 0 := by
    have h := hsum' 2
    rw [h0f 2, h2f 2, h2t 2, hb2, hc2] at h
    linear_combination h
  have ha3 : L (0, true) 3 = L (0, true) 0 := by
    have h := hsum' 3
    rw [h0f 3, h2f 3, h2t 3, hb3, hc3, hb1, hc1] at h
    linear_combination h
  have ha4 : L (0, true) 4 = L (0, true) 0 := by
    have h := hsum' 4
    rw [h0f 4, h2f 4, h2t 4, hb4, hc4, hc1] at h
    linear_combination h
  have ha5 : L (0, true) 5 = L (0, true) 0 := by
    have h := hsum' 5
    rw [h0f 5, h2f 5, h2t 5, hb5, hc5, hb1] at h
    linear_combination h
  have h0t : ∀ v, L (0, true) v = L (0, true) 0 := by
    intro v
    fin_cases v
    · rfl
    · exact ha1
    · exact ha2
    · exact ha3
    · exact ha4
    · exact ha5
    · exact ha6
    · exact ha7
  have h1f : ∀ v, L (1, false) v = L (1, false) 0 := by
    intro v
    fin_cases v
    · rfl
    · exact hb1
    · exact hb2
    · exact hb3.trans hb1
    · exact hb4
    · exact hb5.trans hb1
    · exact hb6
    · exact hb7'
  have h1t : ∀ v, L (1, true) v = L (1, true) 0 := by
    intro v
    fin_cases v
    · rfl
    · exact hc1
    · exact hc2
    · exact hc3.trans hc1
    · exact hc4.trans hc1
    · exact hc5
    · exact hc6'
    · exact hc7
  rintro ⟨i, c⟩ u v
  fin_cases i <;> cases c
  · exact (h0f u).trans (h0f v).symm
  · exact (h0t u).trans (h0t v).symm
  · exact (h1f u).trans (h1f v).symm
  · exact (h1t u).trans (h1t v).symm
  · exact (h2f u).trans (h2f v).symm
  · exact (h2t u).trans (h2t v).symm

/-- The row labels are independent. -/
theorem triple : IndependentTriple graph 0 4 markA markB rows := by
  constructor
  · constructor
    · intro i v
      fin_cases i <;> fin_cases v <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact ⟨0, false, by decide +kernel⟩
  · exact labels

/-- One color class in the independent triple is not connected. -/
theorem disconnected : ¬ Connected graph (color (rows 1) false) := by
  intro h
  let f : City → Bool := ![false, true, false, true, false, true, false, true]
  have hf : ∀ e ∈ color (rows 1) false, f (graph e).1 = f (graph e).2 := by
    intro e he
    fin_cases e <;> simp [color, rows, graph, f] at he ⊢
  have h01 := h f hf 0 1
  simp [f] at h01

/-- The selected edges are distinct incidences at each vertex. -/
theorem marks : ∀ v, markA v ∈ star graph v ∧ markB v ∈ star graph v ∧ markA v ≠ markB v := by
  intro v
  fin_cases v <;> decide +kernel

private theorem bounds (f : City → Bool) :
    (4 ≤ boundary graph f ∨ ∀ i, f i = f 0) ∧
    (2 ≤ (univ.filter fun i => f i = true).card →
      2 ≤ (univ.filter fun i => f i = false).card → 6 ≤ boundary graph f) := by
  let P := fun g : City → Bool => (4 ≤ boundary graph g ∨ ∀ i, g i = g 0) ∧
    (2 ≤ (univ.filter fun i => g i = true).card →
      2 ≤ (univ.filter fun i => g i = false).card → 6 ≤ boundary graph g)
  have h : ∀ a b c d e j k l : Bool, P ![a,b,c,d,e,j,k,l] := by
    unfold P
    decide +kernel
  have hf : f = ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] := by
    funext v
    fin_cases v <;> rfl
  change P f
  exact (congrArg P hf).mpr (h _ _ _ _ _ _ _ _)

theorem quartic : Quartic graph := by
  refine ⟨by decide +kernel,?_⟩
  rintro f ⟨u,v,huv⟩
  exact (bounds f).1.resolve_right fun h => huv ((h u).trans (h v).symm)

theorem six : SixCuts graph := by
  intro S hS hSc
  apply (bounds _).2
  · simpa using hS
  · have h : (univ.filter fun v => decide (v ∈ S) = false) = Sᶜ := by ext; simp
    rwa [h]

/-- All vertices have degree two in the disconnected class. None is isolated. -/
theorem witness : Quartic graph ∧ SixCuts graph ∧
    (star graph 0 ∩ star graph 4).Nonempty ∧
    (∀ v, markA v ∈ star graph v ∧ markB v ∈ star graph v ∧ markA v ≠ markB v) ∧
    IndependentTriple graph 0 4 markA markB rows ∧
    (∀ v, (star graph v ∩ color (rows 1) false).card = 2) ∧
    ¬ Connected graph (color (rows 1) false) :=
  ⟨quartic,six,⟨0,by decide +kernel⟩,marks,triple,by decide +kernel,disconnected⟩

#print axioms triple
#print axioms disconnected
#print axioms marks
#print axioms witness

end
end RailBridge.Paired.IndependentExample
