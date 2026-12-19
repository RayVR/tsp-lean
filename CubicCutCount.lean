import CubicConnector

/-!
# Cut count of an open cubic graph

Each open shore cut is equal to the number of rotation darts between labels of different colors.
On a cubic graph, this count is equal to two times the number of vertices incident to edges of the two colors.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

/-- This map sets the root label to `false` and uses `f` on each other label. -/
def edgeColor {I : Type} [DecidableEq I] (r : I) (f : Child r → Bool) (i : I) : Bool :=
  if h : i = r then false else f ⟨i, h⟩

private theorem incidence_out {I : Type} (R : Equiv.Perm (I × Bool)) (p : I × Bool) :
    incidence R p.1 (if p.2 then 2 else 0) = p := by
  rcases p with ⟨i, b⟩
  cases b <;> rfl

private theorem incidence_in {I : Type} (R : Equiv.Perm (I × Bool)) (p : I × Bool) :
    incidence R p.1 (if p.2 then 3 else 1) = R (R p) := by
  rcases p with ⟨i, b⟩
  cases b <;> rfl

/-- The open shore cut is equal to the number of rotation darts between labels of different colors. -/
theorem outlet_eq_rotation_cut {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (f : Child r → Bool) :
    outlet (lower (openWire R r (fun _ => Equiv.refl (Fin 4))))
      (Prod.fst ∘ openPorts R r hR hR3 (fun _ => Equiv.refl (Fin 4))) f =
      (univ.filter fun p : I × Bool => edgeColor r f p.1 ≠ edgeColor r f (R p).1).card := by
  let ρ₀ : Child r → Equiv.Perm (Fin 4) := fun _ => Equiv.refl (Fin 4)
  let ρI : I → Equiv.Perm (Fin 4) := fun _ => Equiv.refl (Fin 4)
  let c : I × Bool → ℕ := fun p =>
    if edgeColor r f p.1 ≠ edgeColor r f (R p).1 then 1 else 0
  have hwire : (∑ i : I, ∑ j : Fin 4, c (incidence R i j)) = 2 * ∑ p : I × Bool, c p := by
    rw [wire_total R ρI (fun q => c (incidence R q.1 q.2)), two_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    simp only [wire, ρI, Equiv.refl_apply, incidence_in, incidence_out, hR3]
  have hsplit : (∑ j : Fin 4, c (incidence R r j)) +
      (∑ i : Child r, ∑ j : Fin 4, c (incidence R i.1 j)) =
      ∑ i : I, ∑ j : Fin 4, c (incidence R i j) := by
    have hchild : (∑ i : Child r, ∑ j : Fin 4, c (incidence R i.1 j)) =
        ∑ i ∈ univ.erase r, ∑ j : Fin 4, c (incidence R i j) := by
      exact (Finset.sum_subtype (univ.erase r) (fun i => by simp)
        (fun i : I => ∑ j : Fin 4, c (incidence R i j))).symm
    rw [hchild]
    exact Finset.add_sum_erase univ (fun i => ∑ j : Fin 4, c (incidence R i j)) (mem_univ r)
  have hpin : (∑ i : Child r, ∑ j : Fin 4, c (incidence R i.1 j)) =
      (∑ j : Fin 4, c (incidence R r j)) + 2 * ∑ b : Inner R r, c b.1 := by
    rw [pin_total (open_bijective R r hR hR3 ρ₀) (fun q => c (incidence R q.1.1 q.2))]
    congr 1
    · apply sum_congr rfl
      intro j _
      simpa [ρ₀] using congrArg c (open_incidence R r hR hR3 ρ₀ j)
    · rw [two_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro b _
      simp only [openWire, ρ₀, Equiv.refl_apply, incidence_in, incidence_out, hR3]
  have htotal : (∑ b : Inner R r, c b.1) + (∑ j : Fin 4, c (incidence R r j)) =
      ∑ p : I × Bool, c p := by
    omega
  rw [card_filter, ← htotal]
  unfold outlet crossing
  congr 1
  · apply sum_congr rfl
    intro b _
    simp only [lower, openWire, c, edgeColor, b.2.1, b.2.2, ↓reduceDIte]
  · apply sum_congr rfl
    intro j _
    fin_cases j
    · have hne : (R (r, false)).1 ≠ r := (hR (r, false)).symm
      change (f ⟨(R (r, false)).1, hne⟩).toNat = c (r, false)
      simp only [c, edgeColor, ↓reduceDIte, hne]
      cases f ⟨(R (r, false)).1, hne⟩ <;> rfl
    · have hne : (R (R (r, false))).1 ≠ r := fun h =>
        hR (R (R (r, false))) (h.trans (congrArg Prod.fst (hR3 (r, false))).symm)
      change (f ⟨(R (R (r, false))).1, hne⟩).toNat = c (R (R (r, false)))
      simp only [c, hR3, edgeColor, hne, ↓reduceDIte]
      cases f ⟨(R (R (r, false))).1, hne⟩ <;> rfl
    · have hne : (R (r, true)).1 ≠ r := (hR (r, true)).symm
      change (f ⟨(R (r, true)).1, hne⟩).toNat = c (r, true)
      simp only [c, edgeColor, ↓reduceDIte, hne]
      cases f ⟨(R (r, true)).1, hne⟩ <;> rfl
    · have hne : (R (R (r, true))).1 ≠ r := fun h =>
        hR (R (R (r, true))) (h.trans (congrArg Prod.fst (hR3 (r, true))).symm)
      change (f ⟨(R (R (r, true))).1, hne⟩).toNat = c (R (R (r, true)))
      simp only [c, hR3, edgeColor, hne, ↓reduceDIte]
      cases f ⟨(R (R (r, true))).1, hne⟩ <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem mem_edge_iff
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (v : V) (e : ↥G.edgeSet) :
    v ∈ e.1 ↔ ∃ b : Bool, (d (e, b)).fst = v := by
  have hsym : (d (e, true)).fst = (d (e, false)).snd := by
    have h := ht (e, false)
    simp only [Bool.not_false] at h
    rw [h]
    rfl
  rw [← he (e, false), SimpleGraph.Dart.edge, Sym2.mem_iff, ← hsym]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The number of rotation darts between labels of different colors is equal to two times the number of mixed vertices. -/
theorem rotation_cut_eq_two_mul_mixed
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (g : ↥G.edgeSet → Bool) :
    (univ.filter fun p : ↥G.edgeSet × Bool => g p.1 ≠ g (R p).1).card =
      2 * (univ.filter fun v : V =>
        (∃ e : ↥G.edgeSet, v ∈ e.1 ∧ g e = false) ∧
        (∃ e : ↥G.edgeSet, v ∈ e.1 ∧ g e = true)).card := by
  rw [minority_count R g hR3]
  congr 1
  refine Finset.card_bij (fun p _ => (d p).fst) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    have hv0 : (d p).fst ∈ p.1.val := (mem_edge_iff d he ht (d p).fst p.1).2 ⟨p.2, rfl⟩
    have hfst1 : (d (R p)).fst = (d p).fst :=
      ((hsame p (R p)).1 (Or.inr (Or.inl rfl))).symm
    have hv1 : (d p).fst ∈ (R p).1.val :=
      (mem_edge_iff d he ht (d p).fst (R p).1).2 ⟨(R p).2, hfst1⟩
    cases h0 : g p.1 <;> cases h1 : g (R p).1 <;> cases h2 : g (R (R p)).1 <;>
      simp [majority, h0, h1, h2] at hp
    · exact ⟨⟨p.1, hv0, h0⟩, ⟨(R p).1, hv1, h1⟩⟩
    · exact ⟨⟨(R p).1, hv1, h1⟩, ⟨p.1, hv0, h0⟩⟩
  · intro p hp q hq hfst
    simp only [mem_filter, mem_univ, true_and] at hp hq
    rcases (hsame p q).2 hfst with rfl | rfl | rfl
    · rfl
    · rw [← majority_rotate R g hR3 p] at hq
      cases h0 : g p.1 <;> cases h1 : g (R p).1 <;> cases h2 : g (R (R p)).1 <;>
        simp [majority, h0, h1, h2] at hp hq
    · rw [← majority_rotate R g hR3 (R p), ← majority_rotate R g hR3 p] at hq
      cases h0 : g p.1 <;> cases h1 : g (R p).1 <;> cases h2 : g (R (R p)).1 <;>
        simp [majority, h0, h1, h2] at hp hq
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    rcases hv with ⟨⟨e₀, he₀, hg₀⟩, ⟨e₁, he₁, hg₁⟩⟩
    obtain ⟨b₀, hb₀⟩ := (mem_edge_iff d he ht v e₀).1 he₀
    obtain ⟨b₁, hb₁⟩ := (mem_edge_iff d he ht v e₁).1 he₁
    let p : ↥G.edgeSet × Bool := (e₀, b₀)
    let q : ↥G.edgeSet × Bool := (e₁, b₁)
    have hfst : (d p).fst = (d q).fst := hb₀.trans hb₁.symm
    have hdiff : g (R p).1 = true ∨ g (R (R p)).1 = true := by
      rcases (hsame p q).2 hfst with h | h | h
      · have hpeq : e₀ = e₁ := congrArg Prod.fst h
        rw [hpeq, hg₁] at hg₀
        exact Bool.noConfusion hg₀
      · left
        change g (R p).1 = true
        rw [h]
        exact hg₁
      · right
        change g (R (R p)).1 = true
        rw [h]
        exact hg₁
    have hfst1 : (d (R p)).fst = v :=
      (((hsame p (R p)).1 (Or.inr (Or.inl rfl))).symm).trans hb₀
    have hfst2 : (d (R (R p))).fst = v :=
      (((hsame p (R (R p))).1 (Or.inr (Or.inr rfl))).symm).trans hb₀
    cases h1 : g (R p).1 <;> cases h2 : g (R (R p)).1
    · simp [h1, h2] at hdiff
    · refine ⟨R (R p), ?_, hfst2⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← majority_rotate R g hR3 (R p), ← majority_rotate R g hR3 p]
      simp [majority, p, hg₀, h1, h2]
    · refine ⟨R p, ?_, hfst1⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← majority_rotate R g hR3 p]
      simp [majority, p, hg₀, h1, h2]
    · refine ⟨p, ?_, hb₀⟩
      simp only [mem_filter, mem_univ, true_and]
      simp [majority, p, hg₀, h1, h2]

/-- Each vertex incident to edges of the two colors contributes two cut edges. -/
theorem cubic_outlet_eq
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (r : ↥G.edgeSet) (f : Child r → Bool) :
    outlet (lower (openWire R r (fun _ => Equiv.refl (Fin 4))))
      (Prod.fst ∘ openPorts R r hR hR3 (fun _ => Equiv.refl (Fin 4))) f =
      2 * (univ.filter fun v : V =>
        (∃ e : ↥G.edgeSet, v ∈ e.1 ∧ edgeColor r f e = false) ∧
        (∃ e : ↥G.edgeSet, v ∈ e.1 ∧ edgeColor r f e = true)).card := by
  rw [outlet_eq_rotation_cut R r hR hR3 f,
    rotation_cut_eq_two_mul_mixed d R he ht hR3 hsame (edgeColor r f)]

#print axioms outlet_eq_rotation_cut
#print axioms rotation_cut_eq_two_mul_mixed
#print axioms cubic_outlet_eq

end
end CutParityLaw.Triangles
