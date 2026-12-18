import RailVertices
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace RailBridge.Subdivision

open Finset SimpleGraph

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem dart_over_edge (e : ↥G.edgeSet) : ∃ d : G.Dart, d.edge = e.1 := by
  have he := e.2
  revert he
  refine Sym2.inductionOn e.1 ?_
  intro u v huv
  exact ⟨⟨(u, v), huv⟩, rfl⟩

private def baseDart (e : ↥G.edgeSet) : G.Dart :=
  Classical.choose (dart_over_edge e)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] private theorem baseDart_edge (e : ↥G.edgeSet) :
    (baseDart e).edge = e.1 :=
  Classical.choose_spec (dart_over_edge e)

private def edgeDart (p : ↥G.edgeSet × Bool) : G.Dart :=
  if p.2 then (baseDart p.1).symm else baseDart p.1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] private theorem edgeDart_edge (p : ↥G.edgeSet × Bool) :
    (edgeDart p).edge = p.1.1 := by
  cases p with
  | mk e b => cases b <;> simp [edgeDart, SimpleGraph.Dart.edge_symm]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem edgeDart_injective : Function.Injective (edgeDart (G := G)) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ h
  have hef : e = f := by
    apply Subtype.ext
    simpa using congrArg SimpleGraph.Dart.edge h
  subst f
  cases b <;> cases c
  · rfl
  · simp only [edgeDart, Bool.false_eq_true, if_false, if_true] at h
    exact ((baseDart e).symm_ne h.symm).elim
  · simp only [edgeDart, Bool.false_eq_true, if_false, if_true] at h
    exact ((baseDart e).symm_ne h).elim
  · rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem edgeDart_surjective : Function.Surjective (edgeDart (G := G)) := by
  intro d
  let e : ↥G.edgeSet := ⟨d.edge, d.edge_mem⟩
  have he : (baseDart e).edge = d.edge := by simp [e]
  rcases (G.dart_edge_eq_iff (baseDart e) d).mp he with h | h
  · exact ⟨(e, false), by simpa [edgeDart] using h⟩
  · refine ⟨(e, true), ?_⟩
    have := congrArg SimpleGraph.Dart.symm h
    simpa [edgeDart] using this

private def edgeDartEquiv : (↥G.edgeSet × Bool) ≃ G.Dart :=
  Equiv.ofBijective edgeDart ⟨edgeDart_injective, edgeDart_surjective⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] private theorem edgeDartEquiv_apply (p : ↥G.edgeSet × Bool) :
    edgeDartEquiv p = edgeDart p := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] private theorem edgeDart_flip (p : ↥G.edgeSet × Bool) :
    edgeDartEquiv (p.1, !p.2) = (edgeDartEquiv p).symm := by
  cases p with
  | mk e b => cases b <;> simp [edgeDartEquiv, edgeDart]

private abbrev Out (G : SimpleGraph V) (v : V) :=
  {d : G.Dart // d.fst = v}

private theorem out_card (hg : G.IsRegularOfDegree 3) (v : V) :
    Fintype.card (Out G v) = 3 := by
  rw [Fintype.card_subtype]
  rw [G.dart_fst_fiber_card_eq_degree, hg.degree_eq]

private def dartOrder (hg : G.IsRegularOfDegree 3) (v : V) :
    Fin 3 ≃ Out G v :=
  Fintype.equivOfCardEq (out_card hg v).symm

private def fiberCycle (hg : G.IsRegularOfDegree 3) (v : V) :
    Equiv.Perm (Out G v) :=
  (dartOrder hg v).symm.trans ((Equiv.addRight 1).trans (dartOrder hg v))

@[simp] private theorem fiberCycle_three (hg : G.IsRegularOfDegree 3) (v : V)
    (d : Out G v) :
    fiberCycle hg v (fiberCycle hg v (fiberCycle hg v d)) = d := by
  obtain ⟨i, rfl⟩ := (dartOrder hg v).surjective d
  fin_cases i <;> simp [fiberCycle]

private theorem fiberCycle_or (hg : G.IsRegularOfDegree 3) (v : V)
    (d e : Out G v) :
    d = e ∨ fiberCycle hg v d = e ∨ fiberCycle hg v (fiberCycle hg v d) = e := by
  obtain ⟨i, rfl⟩ := (dartOrder hg v).surjective d
  obtain ⟨j, rfl⟩ := (dartOrder hg v).surjective e
  fin_cases i <;> fin_cases j <;> simp [fiberCycle]

private def dartSigma : G.Dart ≃ Σ v : V, Out G v where
  toFun d := ⟨d.fst, ⟨d, rfl⟩⟩
  invFun d := d.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v, ⟨d, hd⟩⟩
    subst v
    rfl

private def sigmaCycle (hg : G.IsRegularOfDegree 3) :
    Equiv.Perm (Σ v : V, Out G v) :=
  Equiv.sigmaCongrRight (fun v => fiberCycle hg v)

private def dartCycle (hg : G.IsRegularOfDegree 3) : Equiv.Perm G.Dart :=
  dartSigma.trans ((sigmaCycle hg).trans dartSigma.symm)

@[simp] private theorem dartSigma_cycle (hg : G.IsRegularOfDegree 3) (d : G.Dart) :
    dartSigma (dartCycle hg d) = sigmaCycle hg (dartSigma d) := by
  simp [dartCycle]

@[simp] private theorem dartCycle_apply (hg : G.IsRegularOfDegree 3) (d : G.Dart) :
    dartCycle hg d = (fiberCycle hg d.fst ⟨d, rfl⟩).1 := rfl

@[simp] private theorem dartCycle_fst (hg : G.IsRegularOfDegree 3) (d : G.Dart) :
    (dartCycle hg d).fst = d.fst :=
  (fiberCycle hg d.fst ⟨d, rfl⟩).2

private theorem dartCycle_three (hg : G.IsRegularOfDegree 3) (d : G.Dart) :
    dartCycle hg (dartCycle hg (dartCycle hg d)) = d := by
  apply dartSigma.injective
  simp [dartCycle, sigmaCycle]

private theorem dartCycle_ne (hg : G.IsRegularOfDegree 3) (d : G.Dart) :
    dartCycle hg d ≠ d := by
  intro h
  have h' : fiberCycle hg d.fst ⟨d, rfl⟩ = ⟨d, rfl⟩ :=
    Subtype.ext h
  obtain ⟨i, hi⟩ := (dartOrder hg d.fst).surjective ⟨d, rfl⟩
  rw [← hi] at h'
  fin_cases i <;> simp [fiberCycle] at h'

private theorem dartCycle_or_of_fst (hg : G.IsRegularOfDegree 3) (d e : G.Dart)
    (h : d.fst = e.fst) :
    d = e ∨ dartCycle hg d = e ∨ dartCycle hg (dartCycle hg d) = e := by
  let e' : Out G d.fst := ⟨e, h.symm⟩
  rcases fiberCycle_or hg d.fst ⟨d, rfl⟩ e' with hde | hde | hde
  · exact Or.inl (congrArg Subtype.val hde)
  · exact Or.inr (Or.inl (congrArg Subtype.val hde))
  · refine Or.inr (Or.inr ?_)
    let z := fiberCycle hg d.fst (fiberCycle hg d.fst ⟨d, rfl⟩)
    have hc : dartSigma (dartCycle hg (dartCycle hg d)) = ⟨d.fst, z⟩ := by
      rw [dartSigma_cycle, dartSigma_cycle]
      rfl
    have hv : dartCycle hg (dartCycle hg d) = z.1 := by
      have := congrArg dartSigma.symm hc
      simpa using this
    exact hv.trans (congrArg Subtype.val hde)

private def railCycle (hg : G.IsRegularOfDegree 3) :
    Equiv.Perm (↥G.edgeSet × Bool) :=
  edgeDartEquiv.trans ((dartCycle hg).trans edgeDartEquiv.symm)

@[simp] private theorem edgeDartEquiv_railCycle (hg : G.IsRegularOfDegree 3)
    (p : ↥G.edgeSet × Bool) :
    edgeDartEquiv (railCycle hg p) = dartCycle hg (edgeDartEquiv p) := by
  simp [railCycle]

private theorem railSame_iff (hg : G.IsRegularOfDegree 3)
    (p q : ↥G.edgeSet × Bool) :
    Same (railCycle hg) p q ↔
      (edgeDartEquiv p).fst = (edgeDartEquiv q).fst := by
  constructor
  · rintro (h | h | h)
    · simp [h]
    · rw [← h, edgeDartEquiv_railCycle]
      exact (dartCycle_fst hg _).symm
    · rw [← h, edgeDartEquiv_railCycle, edgeDartEquiv_railCycle]
      exact ((dartCycle_fst hg _).trans (dartCycle_fst hg _)).symm
  · intro h
    rcases dartCycle_or_of_fst hg (edgeDartEquiv p) (edgeDartEquiv q) h with h | h | h
    · exact Or.inl (edgeDartEquiv.injective h)
    · exact Or.inr (Or.inl (edgeDartEquiv.injective
        ((edgeDartEquiv_railCycle hg p).trans h)))
    · exact Or.inr (Or.inr (edgeDartEquiv.injective (by
        calc
          edgeDartEquiv (railCycle hg (railCycle hg p)) =
              dartCycle hg (edgeDartEquiv (railCycle hg p)) := edgeDartEquiv_railCycle hg _
          _ = dartCycle hg (dartCycle hg (edgeDartEquiv p)) := by
            rw [edgeDartEquiv_railCycle]
          _ = edgeDartEquiv q := h)))

theorem exists_cubic_darts (hg : G.IsRegularOfDegree 3) :
    ∃ (d : (↥G.edgeSet × Bool) ≃ G.Dart)
      (R : Equiv.Perm (↥G.edgeSet × Bool)),
      (∀ p, (d p).edge = p.1.val) ∧
      (∀ p, d (p.1, !p.2) = (d p).symm) ∧
      (∀ p, p.1 ≠ (R p).1) ∧
      (∀ p, R (R (R p)) = p) ∧
      Simple R ∧
      ∀ p q, Same R p q ↔ (d p).fst = (d q).fst := by
  refine ⟨edgeDartEquiv, railCycle hg, edgeDart_edge, edgeDart_flip, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have he : (edgeDartEquiv p).edge = (edgeDartEquiv (railCycle hg p)).edge := by
      rw [edgeDartEquiv_apply, edgeDartEquiv_apply, edgeDart_edge, edgeDart_edge]
      exact congrArg Subtype.val hp
    rw [edgeDartEquiv_railCycle] at he
    have hf := dartCycle_fst hg (edgeDartEquiv p)
    rcases (G.dart_edge_eq_iff (edgeDartEquiv p)
      (dartCycle hg (edgeDartEquiv p))).mp he with h | h
    · exact dartCycle_ne hg _ h.symm
    · have hs : (dartCycle hg (edgeDartEquiv p)).fst =
          (dartCycle hg (edgeDartEquiv p)).snd := by
        exact hf.trans (congrArg (fun e : G.Dart => e.fst) h)
      exact (SimpleGraph.Dart.fst_ne_snd (dartCycle hg (edgeDartEquiv p))) hs
  · intro p
    apply edgeDartEquiv.injective
    simp only [edgeDartEquiv_railCycle]
    exact dartCycle_three hg _
  · intro p q hpq hsame
    have hfst := (railSame_iff hg p q).mp hsame
    intro hflip
    have hfst' := (railSame_iff hg (p.1, !p.2) (q.1, !q.2)).mp hflip
    have hsnd : (edgeDartEquiv p).snd = (edgeDartEquiv q).snd := by
      rw [edgeDart_flip, edgeDart_flip] at hfst'
      exact hfst'
    have hd : edgeDartEquiv p = edgeDartEquiv q :=
      SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd)
    have : p = q := edgeDartEquiv.injective hd
    exact hpq (congrArg Prod.fst this)
  · exact railSame_iff hg

#print axioms exists_cubic_darts

end

end RailBridge.Subdivision
