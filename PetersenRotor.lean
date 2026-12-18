import Petersen
import PathSubtour

/-!
# Rotation at Petersen vertices

The permutation cycles through the three edge ends at each vertex.
If one vertex splits the incident edges, the other pentagon connects all five spokes.
-/

namespace Petersen

open Finset

noncomputable section

abbrev Edge := Fin 15

abbrev Port := Edge × Bool

private def falseNext : Edge → Port :=
  ![(5, false), (6, false), (7, false), (8, false), (9, false),
    (4, true), (0, true), (1, true), (2, true), (3, true),
    (5, true), (6, true), (7, true), (8, true), (9, true)]

private def trueNext : Edge → Port :=
  ![(1, false), (2, false), (3, false), (4, false), (0, false),
    (13, true), (14, true), (10, true), (11, true), (12, true),
    (12, false), (13, false), (14, false), (10, false), (11, false)]

private def rotorFun (p : Port) : Port :=
  if p.2 then trueNext p.1 else falseNext p.1

def rotor : Equiv.Perm Port :=
  Equiv.ofBijective rotorFun (by decide +kernel)

@[simp] theorem rotor_apply (p : Port) : rotor p = rotorFun p := rfl

theorem rotor_ne : ∀ p : Port, p.1 ≠ (rotor p).1 := by
  decide +kernel

theorem rotor_three : ∀ p : Port, rotor (rotor (rotor p)) = p := by
  decide +kernel

theorem rotor_simple : ∀ p q : Port, p.1 ≠ q.1 →
    (p = q ∨ rotor p = q ∨ rotor (rotor p) = q) →
    ¬((p.1, !p.2) = (q.1, !q.2) ∨
      rotor (p.1, !p.2) = (q.1, !q.2) ∨
      rotor (rotor (p.1, !p.2)) = (q.1, !q.2)) := by
  decide +kernel

private def source : Edge → City :=
  ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

private def target : Edge → City :=
  ![1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 7, 8, 9, 5, 6]

def edgeEnd (p : Port) : City := if p.2 then target p.1 else source p.1

theorem edge_ends_adj (e : Edge) : adj (edgeEnd (e, false)) (edgeEnd (e, true)) = true := by
  fin_cases e <;> decide

@[simp] theorem edgeEnd_rotor (p : Port) : edgeEnd (rotor p) = edgeEnd p := by
  fin_cases p <;> decide

private def mark : City → Port :=
  ![(0, false), (1, false), (2, false), (3, false), (4, false),
    (10, false), (11, false), (12, false), (13, false), (14, false)]

private def incidenceFun (q : City × Fin 3) : Port :=
  rotor^[q.2.val] (mark q.1)

private def incidence : (City × Fin 3) ≃ Port :=
  Equiv.ofBijective incidenceFun (by decide +kernel)

private def localConstant (g : Edge → Bool) (v : City) : Prop :=
  g (mark v).1 = g (rotor (mark v)).1 ∧
    g (rotor (mark v)).1 = g (rotor (rotor (mark v))).1

private def turns (g : Edge → Bool) (v : City) : ℕ :=
  (if g (mark v).1 ≠ g (rotor (mark v)).1 then 1 else 0) +
  (if g (rotor (mark v)).1 ≠ g (rotor (rotor (mark v))).1 then 1 else 0) +
  (if g (rotor (rotor (mark v))).1 ≠ g (mark v).1 then 1 else 0)

private theorem turns_two_of_not_constant (g : Edge → Bool) (v : City)
    (h : ¬localConstant g v) : turns g v = 2 := by
  unfold localConstant at h
  unfold turns
  generalize g (mark v).1 = a at h ⊢
  generalize g (rotor (mark v)).1 = b at h ⊢
  generalize g (rotor (rotor (mark v))).1 = c at h ⊢
  cases a <;> cases b <;> cases c <;> simp_all

private theorem crossing_count (g : Edge → Bool) :
    (univ.filter fun p : Port ↦ g p.1 ≠ g (rotor p).1).card =
      ∑ v, turns g v := by
  let f : Port → ℕ := fun p ↦ if g p.1 ≠ g (rotor p).1 then 1 else 0
  have hf : (∑ p, f p) = (univ.filter fun p : Port ↦
      g p.1 ≠ g (rotor p).1).card := by
    simpa [f] using sum_boole (α := ℕ)
      (fun p : Port ↦ g p.1 ≠ g (rotor p).1) univ
  rw [← hf, ← Equiv.sum_comp incidence f, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  rw [show (∑ k : Fin 3, f (incidence (v, k))) = turns g v by
    have hh : rotorFun (rotorFun (rotorFun (mark v))) = mark v := by
      simpa only [rotor_apply] using rotor_three (mark v)
    norm_num [Fin.sum_univ_succ, f, incidence, incidenceFun, turns,
      Function.iterate_succ_apply', pow_two, hh]
    ac_rfl]

private theorem constant_of_one_split (g : Edge → Bool) (w : City)
    (h : ∀ v, v ≠ w → localConstant g v) : ∀ e, g e = g 5 := by
  have hs : g 6 = g 5 ∧ g 7 = g 5 ∧ g 8 = g 5 ∧ g 9 = g 5 := by
    by_cases hw : w.val < 5
    · have a : g 10 = g 5 ∧ g 5 = g 13 := h 5 (by rintro rfl; exact absurd hw (by decide))
      have b : g 11 = g 6 ∧ g 6 = g 14 := h 6 (by rintro rfl; exact absurd hw (by decide))
      have c : g 12 = g 7 ∧ g 7 = g 10 := h 7 (by rintro rfl; exact absurd hw (by decide))
      have d : g 13 = g 8 ∧ g 8 = g 11 := h 8 (by rintro rfl; exact absurd hw (by decide))
      have e : g 14 = g 9 ∧ g 9 = g 12 := h 9 (by rintro rfl; exact absurd hw (by decide))
      have u := d.1.symm.trans a.2.symm
      have v := b.1.symm.trans (d.2.symm.trans u)
      exact ⟨v, c.2.trans a.1, u, e.1.symm.trans (b.2.symm.trans v)⟩
    · have a : g 0 = g 5 ∧ g 5 = g 4 := h 0 (by rintro rfl; exact absurd hw (by decide))
      have b : g 1 = g 6 ∧ g 6 = g 0 := h 1 (by rintro rfl; exact absurd hw (by decide))
      have c : g 2 = g 7 ∧ g 7 = g 1 := h 2 (by rintro rfl; exact absurd hw (by decide))
      have d : g 3 = g 8 ∧ g 8 = g 2 := h 3 (by rintro rfl; exact absurd hw (by decide))
      have e : g 4 = g 9 ∧ g 9 = g 3 := h 4 (by rintro rfl; exact absurd hw (by decide))
      have u := b.2.trans a.1
      have v := c.2.trans (b.1.trans u)
      exact ⟨u, v, d.2.trans (c.1.trans v), e.1.symm.trans a.2.symm⟩
  have he : ∀ (v : City) (e : Edge), ∃ t : City, t ≠ v ∧
      ((mark t).1 = e ∨ (rotor (mark t)).1 = e ∨ (rotor (rotor (mark t))).1 = e) := by
    decide +kernel
  have hn (v : City) : g (rotor (mark v)).1 = g 5 := by
    fin_cases v <;> first | rfl | exact hs.1 | exact hs.2.1 | exact hs.2.2.1 | exact hs.2.2.2
  intro i
  obtain ⟨v, hv, hi⟩ := he w i
  obtain ⟨h₁, h₂⟩ := h v hv
  rcases hi with h | h | h <;> subst i
  · exact h₁.trans (hn v)
  · exact hn v
  · exact h₂.symm.trans (hn v)

theorem rotor_four (g : Edge → Bool) (hg : PathSubtour.Nonconstant g) :
    4 ≤ (univ.filter fun p : Port ↦ g p.1 ≠ g (rotor p).1).card := by
  rw [crossing_count]
  by_contra hlt
  have hsmall : (∑ v, turns g v) < 4 := by omega
  have hex : ∃ w, ¬localConstant g w := by
    by_contra hall
    have hc : ∀ v, localConstant g v := fun v ↦ not_not.mp (not_exists.mp hall v)
    have hconst := constant_of_one_split g 0 (fun v _ ↦ hc v)
    obtain ⟨i, j, hij⟩ := hg
    exact hij ((hconst i).trans (hconst j).symm)
  obtain ⟨w, hw⟩ := hex
  have htw : turns g w = 2 := turns_two_of_not_constant g w hw
  have hother : ∀ v, v ≠ w → localConstant g v := by
    intro v hv
    by_contra hvc
    have htv : turns g v = 2 := turns_two_of_not_constant g v hvc
    have hsub : ({w, v} : Finset City) ⊆ univ := subset_univ _
    have hle : (∑ x ∈ ({w, v} : Finset City), turns g x) ≤
        ∑ x ∈ (univ : Finset City), turns g x :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ ↦ Nat.zero_le (turns g x))
    have hfour : 4 ≤ ∑ x, turns g x := by
      calc
        4 = ∑ x ∈ ({w, v} : Finset City), turns g x := by
          rw [sum_insert (by simp [hv.symm]), sum_singleton, htw, htv]
        _ ≤ ∑ x ∈ (univ : Finset City), turns g x := hle
        _ = ∑ x, turns g x := by simp
    exact (not_lt_of_ge hfour) hsmall
  have hconst := constant_of_one_split g w hother
  obtain ⟨i, j, hij⟩ := hg
  exact hij ((hconst i).trans (hconst j).symm)

#print axioms rotor
#print axioms rotor_ne
#print axioms rotor_three
#print axioms rotor_simple
#print axioms edge_ends_adj
#print axioms rotor_four

end

end Petersen
