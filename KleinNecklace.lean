import KleinBarrier
import PetersenPole

/-!
# A two-bit flow with no three walks

Four squares form a chain. Join its ends to the two boundary
pairs of the Petersen fragment. Eight triangles represent the
vertices of that fragment. Each edge represents a unit path.
-/

namespace RailBridge.CapWord.Necklace

open Finset Binary Klein FractionalCuts
noncomputable section

abbrev Edge := Fin 20
abbrev Port := Edge × Bool

/-- Labels 0 to 7 form the eight-cycle, 8 and 9 are chords.
Pairs from 10 to 19 are the links between successive cycles. -/
private def first : Edge → Port :=
  ![(10, false),(8, false),(18, true),(9, false),(11, false),
  (8, true),(19, true),(9, true),(0, true),(2, true),
  (7, true),(3, true),(13, false),(11, true),(15, false),
  (13, true),(17, false),(15, true),(19, false),(17, true)]

private def last : Edge → Port :=
  ![(1, false),(2, false),(3, false),(4, false),(5, false),
  (6, false),(7, false),(0, false),(4, true),(6, true),
  (12, false),(10, true),(14, false),(12, true),(16, false),
  (14, true),(18, false),(16, true),(1, true),(5, true)]

private def turn (p : Port) : Port := if p.2 then last p.1 else first p.1

def rotor : Equiv.Perm Port := Equiv.ofBijective turn (by decide +kernel)

theorem loopless : ∀ p : Port, p.1 ≠ (rotor p).1 := by decide +kernel

private def triangle : Fin 8 → Port := ![(7, true), (0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true)]

private def square : Fin 4 → Port := ![(11, true), (13, true), (15, true), (17, true)]

/-- The eight triangles and four squares exhaust the 40 ports. -/
theorem cycles :
    (∀ i, rotor (rotor (rotor (triangle i))) = triangle i) ∧
    (∀ j, rotor (rotor (rotor (rotor (square j)))) = square j) ∧
    (∀ p, (∃ i, p = triangle i ∨ p = rotor (triangle i) ∨ p = rotor (rotor (triangle i))) ∨
      ∃ j, p = square j ∨ p = rotor (square j) ∨ p = rotor (rotor (square j)) ∨
        p = rotor (rotor (rotor (square j)))) := by
  decide +kernel

/-- Alternate two values on the eight-cycle. Use the third everywhere else. -/
theorem flow : KleinFlow rotor := by
  let z : Edge → Tint := ![(1,0), (0,1), (1,0), (0,1), (1,0), (0,1), (1,0), (0,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
  let f : Edge → Tint :=
    ![(1,1),(1,1),(1,1),(1,1),(1,1),
  (1,1),(1,1),(1,1),(0,0),(0,0),
  (0,0),(0,0),(0,0),(1,1),(0,0),
  (1,1),(0,0),(1,1),(0,0),(1,1)]
  let g : Edge → Tint :=
    ![(1,0),(0,1),(1,0),(0,1),(1,0),
  (0,1),(1,0),(0,1),(0,0),(0,0),
  (1,1),(0,0),(1,1),(0,0),(1,1),
  (0,0),(1,1),(0,0),(0,0),(0,0)]
  let c (p : Port) := if p.2 then g p.1 else f p.1
  have hc : ∀ p, c (rotor p) + c p = z (rotor p).1 := by
    unfold c f g z
    decide +kernel
  refine potentials.mpr ⟨z,c,?_,?_⟩
  · unfold z
    decide +kernel
  intro p
  simpa using hc (rotor.symm p)

private def rank : Bool → Edge → ℕ
  | false => ![0, 2, 11, 4, 3, 2, 10, 13, 1, 12, 14, 5, 7, 6, 8, 7, 9, 8, 10, 9]
  | true => ![0, 6, 5, 4, 13, 3, 2, 1, 14, 3, 11, 12, 10, 11, 9, 10, 8, 9, 7, 4]

private def port (e : Edge) (b : Bool) : Port :=
  (e, if e = 3 ∨ e = 4 then !b else b)

private theorem decrease : ∀ b e, e ≠ 0 → rank b (rotor (port e b)).1 < rank b e := by
  decide +kernel

/-- Two disjoint directed trees lead to label zero. Each proper cut
has at least two exits and the same number of entries. -/
theorem four (g : Edge → Bool) (hg : PathSubtour.Nonconstant g) :
    4 ≤ (univ.filter fun p : Port => g p.1 ≠ g (rotor p).1).card := by
  let S := univ.filter fun e => g e ≠ g 0
  have hS : S.Nonempty := by
    obtain ⟨i,j,h⟩ := hg
    by_cases hi : g i = g 0
    · exact ⟨j,mem_filter.mpr ⟨mem_univ _,fun hj => h (hi.trans hj.symm)⟩⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let T := univ.filter fun p : Port => p.1 ∈ S ∧ (rotor p).1 ∉ S
  have hex (b : Bool) : ∃ e, port e b ∈ T := by
    obtain ⟨e,he,hm⟩ := exists_min_image S (rank b) hS
    have hn : e ≠ 0 := by rintro rfl; simp [S] at he
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he,
      fun h => not_le_of_gt (decrease b e hn) (hm _ h)⟩⟩
  obtain ⟨e,he⟩ := hex false
  obtain ⟨f,hf⟩ := hex true
  have hn : port e false ≠ port f true :=
    (show ∀ i j, port i false ≠ port j true by decide +kernel) e f
  have ht : 2 ≤ T.card := by
    have hi : ({port e false,port f true} : Finset Port) ⊆ T := insert_subset he (singleton_subset_iff.mpr hf)
    simpa [hn] using card_le_card hi
  let w (p : Port) : ℕ := if p.1 ∈ S then 1 else 0
  have h (p : Port) :
      (if g p.1 ≠ g (rotor p).1 then 1 else 0) + w p =
      2 * (if p.1 ∈ S ∧ (rotor p).1 ∉ S then 1 else 0) + w (rotor p) := by
    simp only [w,S,mem_filter,mem_univ,true_and]
    cases g p.1 <;> cases g (rotor p).1 <;> cases g 0 <;> decide
  have hsum := sum_congr (s₁ := univ) rfl (fun p _ => h p)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,Equiv.sum_comp rotor w] at hsum
  rw [card_filter,Nat.add_right_cancel hsum]
  unfold T at ht
  rw [card_filter] at ht
  exact Nat.mul_le_mul_left 2 ht

private def ring : Fin 8 → Edge := ![0,1,2,3,4,5,6,7]
private def stem : Fin 8 → Edge := ![10,8,18,9,11,8,19,9]

private theorem forced (z : Edge → Tint) (hz : ∀ e, z e ≠ 0)
    (hs : ∀ S : Finset Port, (∀ p, p ∈ S ↔ rotor p ∈ S) → ∑ p ∈ S, z p.1 = 0) :
    ∀ i, z (square i).1 = z (rotor (square i)).1 := by
  have ht (i : Fin 8) : z (ring (i - 1)) + z (ring i) = z (stem i) := by
    let p := triangle i
    have hd : p ≠ rotor p ∧ p ≠ rotor (rotor p) ∧ rotor p ≠ rotor (rotor p) := by
      unfold p
      revert i
      decide +kernel
    have hc : (triangle i).1 = ring (i - 1) ∧ (rotor (triangle i)).1 = ring i ∧
        (rotor (rotor (triangle i))).1 = stem i := by
      revert i
      decide +kernel
    have he (q : Port) :
        q ∈ ({p,rotor p,rotor (rotor p)} : Finset Port) ↔
        rotor q ∈ ({p,rotor p,rotor (rotor p)} : Finset Port) := by
      simp only [mem_insert,mem_singleton,Equiv.apply_eq_iff_eq,
        show rotor q = p ↔ q = rotor (rotor p) by
          rw [← rotor.apply_eq_iff_eq (x := q) (y := rotor (rotor p)),show rotor (rotor (rotor p)) = p from cycles.1 i]]
      tauto
    have h := hs _ he
    rw [sum_insert (by simp [hd.1,hd.2.1]),sum_insert (by simp [hd.2.2]),sum_singleton,
      ← add_assoc,clear] at h
    unfold p at h
    rwa [hc.1,hc.2.1,hc.2.2] at h
  have he := Petersen.equal_ports (z ∘ ring) (z ∘ stem) (fun i => hz _) (fun i => hz _) ht rfl rfl
  have h₀ : z 10 = z 11 := he.1
  have next (i : Fin 4) : z (square i).1 = z (rotor (square i)).1 →
      z (rotor (rotor (square i))).1 = z (rotor (rotor (rotor (square i)))).1 := by
    let p := square i
    let u := rotor p
    let v := rotor u
    let w := rotor v
    have hd : p ≠ u ∧ p ≠ v ∧ p ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
      unfold w v u p
      revert i
      decide +kernel
    have hc (q : Port) : q ∈ ({p,u,v,w} : Finset Port) ↔ rotor q ∈ ({p,u,v,w} : Finset Port) := by
      have h : rotor q = p ↔ q = w := by
        rw [← rotor.apply_eq_iff_eq (x := q) (y := w),show rotor w = p from cycles.2.1 i]
      simp only [w,v,u,mem_insert,mem_singleton,Equiv.apply_eq_iff_eq,h]
      tauto
    have h := hs _ hc
    rw [sum_insert (by simp [hd.1,hd.2.1,hd.2.2.1]),
      sum_insert (by simp [hd.2.2.2.1,hd.2.2.2.2.1]),
      sum_insert (by simp [hd.2.2.2.2.2]),sum_singleton,← add_assoc] at h
    intro ha
    rw [(clear _ _).mpr ha,zero_add,clear] at h
    exact h
  have h₁ : z 12 = z 13 := next 0 h₀.symm
  have h₂ : z 14 = z 15 := next 1 h₁.symm
  have h₃ : z 16 = z 17 := next 2 h₂.symm
  intro i
  fin_cases i
  · exact h₀.symm
  · exact h₁.symm
  · exact h₂.symm
  · exact h₃.symm

/-- Keep all the links strictly after the first square up to the second. -/
private def between (i j : Fin 4) (e : Edge) : Bool :=
  decide (12 + 2 * min i.val j.val ≤ e.val ∧ e.val < 12 + 2 * max i.val j.val)

private theorem cuts (i j : Fin 4) (h : i ≠ j) :
    ∃ g : Edge → Bool, PathSubtour.Nonconstant g ∧
      ∀ p, g p.1 ≠ g (rotor p).1 →
        p = rotor.symm (square i) ∨ p = rotor (square i) ∨
        p = rotor.symm (square j) ∨ p = rotor (square j) := by
  have hn : ∀ k l : Fin 4, k ≠ l → ∃ e, between k l e ≠ between k l 0 := by decide +kernel
  obtain ⟨e,he⟩ := hn i j h
  refine ⟨between i j,⟨e,0,he⟩,?_⟩
  simp only [Equiv.eq_symm_apply]
  clear h he e
  revert i j
  decide +kernel

/-- Even a separate two-bit flow for each row cannot pay for
the eight sides of the four passages. This holds for any number
of rows and arbitrary probability weights. -/
theorem no_flow_mixture {I : Type} [Fintype I] (w : I → Port → ℕ)
    (μ : I → ℝ) (hn : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1)
    (hc : ∀ i, Connected (fun p => (p.1,(rotor p).1)) (univ.filter fun p => 0 < w i p))
    (hp : ∀ i, ∃ z : Edge → Tint, (∀ e, z e ≠ 0) ∧
      (∀ S : Finset Port, (∀ p, p ∈ S ↔ rotor p ∈ S) → ∑ p ∈ S, z p.1 = 0) ∧
      ∀ p, (w i p : ZMod 2) + w i (rotor.symm p) = (z p.1).1) :
    ¬ (∀ p, ∑ i, μ i * w i p ≤ 2 / 3) := by
  intro hu
  let a := fun j => rotor.symm (square j)
  let b := fun j => rotor (square j)
  have low (i : I) : (6 : ℝ) ≤ ∑ j, ((w i (a j) : ℝ) + w i (b j)) := by
    obtain ⟨z,hz,hs,he⟩ := hp i
    have h := passage_cost square cuts (w i) (hc i)
      (fun j => passage_even he _ (forced z hz hs j))
    rw [Fintype.card_fin] at h
    have hl : 6 ≤ ∑ j, (w i (a j) + w i (b j)) := by unfold a b; omega
    exact_mod_cast hl
  have h : (∑ i, μ i * 6) ≤ ∑ _j : Fin 4, (2 / 3 + 2 / 3 : ℝ) := by
    apply (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (low i) (hn i))).trans
    simp_rw [mul_sum,mul_add]
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [sum_add_distrib]
    exact add_le_add (hu _) (hu _)
  rw [← sum_mul,hm,sum_const,card_univ,Fintype.card_fin] at h
  norm_num at h

#print axioms no_flow_mixture

/-- The four squares exclude every possible choice of three rows. -/
theorem no_rows : ¬ Subdivision.LineCore.SplitCover rotor 1 :=
  no_three loopless square forced cuts

open Subdivision

/-- The same obstruction works at every choice of path lengths from two steps on.
The flow exists and no three walks respect even the upper bound on counts. -/
theorem obstruction {L : Edge → ℕ} (hL : ∀ e, 2 ≤ L e) (r : VarCity L) :
    KleinFlow rotor ∧ ∃ x, SubtourFeasible x ∧ VarValue r rotor x ∧ ¬ WalkBudget x 1 := by
  obtain ⟨x,hx,hv⟩ := variable_rail_point (fun e => by have := hL e; omega) r rotor loopless four
  exact ⟨flow,x,hx,hv,no_budget square forced cuts r (varRails L)
    (varRails_disjoint L) (varRails_cover L) (by intro e; rw [varRails_length]; have := hL e; omega)
    (varRails_nodup L) hx hv⟩

#print axioms cycles
#print axioms obstruction

end
end RailBridge.CapWord.Necklace
