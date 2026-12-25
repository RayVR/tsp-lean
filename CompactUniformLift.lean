import ExpansionSimple
import ColoredExpansion

/-!
# An eight-vertex bipartite lift

A four-regular support replaces each base vertex by a bipartite graph on
eight vertices. The local graph is `K₄,₄` with two independent edges removed.
The four deficient vertices receive the external edges.
-/

namespace RailBridge.Join

open Finset FractionalCuts CutObjectives

noncomputable section

abbrev CompactVertex := Fin 4 × Bool

def compactEdge (e : Fin 14) : CompactVertex × CompactVertex :=
  ![((0, false), (1, true)),
    ((0, false), (2, true)),
    ((0, false), (3, true)),
    ((1, false), (0, true)),
    ((1, false), (2, true)),
    ((1, false), (3, true)),
    ((2, false), (0, true)),
    ((2, false), (1, true)),
    ((2, false), (2, true)),
    ((2, false), (3, true)),
    ((3, false), (0, true)),
    ((3, false), (1, true)),
    ((3, false), (2, true)),
    ((3, false), (3, true))] e

def compactPort (p : Fin 4) : CompactVertex :=
  ![(0, false), (1, false), (0, true), (1, true)] p

/-- The two visits use paths with edge indices 6,8,1 and 11,13,5. -/
def visitStep (e : Fin 14) : Bool :=
  decide (e = 6 ∨ e = 8 ∨ e = 1 ∨ e = 11 ∨ e = 13 ∨ e = 5)

private theorem compact_edge_loopless (e : Fin 14) :
    (compactEdge e).1 ≠ (compactEdge e).2 := by
  fin_cases e <;> decide

private theorem compact_edge_bipartite (e : Fin 14) :
    (compactEdge e).1.2 = false ∧ (compactEdge e).2.2 = true := by
  fin_cases e <;> decide

theorem compact_port_injective : Function.Injective compactPort := by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp_all [compactPort]

private theorem compact_edge_unique (e f : Fin 14)
    (h : (compactEdge e).1 = (compactEdge f).1 ∧
      (compactEdge e).2 = (compactEdge f).2) : e = f := by
  fin_cases e <;> fin_cases f <;> simp_all [compactEdge]

private theorem compact_degree (q : CompactVertex → ℕ) :
    (∑ e, (q (compactEdge e).1 + q (compactEdge e).2)) +
      ∑ p, q (compactPort p) = 4 * ∑ v, q v := by
  have h₃ : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := by decide
  norm_num [compactEdge, compactPort, Fintype.sum_prod_type,
    Fintype.sum_bool, Fin.sum_univ_succ, Fin.ext_iff, Fin.val_succ]
  rw [h₃]
  ring

private theorem compact_three_cut (f : CompactVertex → Bool)
    (hf : PathSubtour.Nonconstant f) : 3 ≤ boundary compactEdge f := by
  by_cases hleft : ∀ i : Fin 4, f (i, false) = f (2, false)
  · by_cases hright : ∀ i : Fin 4, f (i, true) = f (2, true)
    · have hop : f (2, false) ≠ f (2, true) := by
        intro heq
        obtain ⟨u, v, huv⟩ := hf
        apply huv
        rcases u with ⟨u, bu⟩
        rcases v with ⟨v, bv⟩
        cases bu <;> cases bv <;> simp_all
      norm_num [boundary, compactEdge, Fin.sum_univ_succ]
      simp_rw [hleft, hright]
      cases h₀ : f (2, false) <;> cases h₁ : f (2, true) <;> simp_all [jump]
    · push_neg at hright
      obtain ⟨i, hi⟩ := hright
      have hpair (j : Fin 4) :
          jump (f (j, false)) (f (2, true)) +
            jump (f (j, false)) (f (i, true)) = 1 := by
        rw [hleft j]
        cases h₀ : f (2, false) <;> cases h₁ : f (2, true) <;>
          cases h₂ : f (i, true) <;> simp_all [jump]
      fin_cases i
      · have h₁ := hpair 1
        have h₂ := hpair 2
        have h₃ := hpair 3
        norm_num [Fin.ext_iff] at h₁ h₂ h₃
        norm_num [boundary, compactEdge, Fin.sum_univ_succ]
        omega
      · have h₀ := hpair 0
        have h₂ := hpair 2
        have h₃ := hpair 3
        norm_num [Fin.ext_iff] at h₀ h₂ h₃
        norm_num [boundary, compactEdge, Fin.sum_univ_succ]
        omega
      · exact (hi rfl).elim
      · have h₀ := hpair 0
        have h₁ := hpair 1
        have h₂ := hpair 2
        change jump (f (0, false)) (f (2, true)) +
          jump (f (0, false)) (f (3, true)) = 1 at h₀
        change jump (f (1, false)) (f (2, true)) +
          jump (f (1, false)) (f (3, true)) = 1 at h₁
        change jump (f (2, false)) (f (2, true)) +
          jump (f (2, false)) (f (3, true)) = 1 at h₂
        norm_num [boundary, compactEdge, Fin.sum_univ_succ]
        omega
  · push_neg at hleft
    obtain ⟨i, hi⟩ := hleft
    have hpair (j : Fin 4) :
        jump (f (2, false)) (f (j, true)) +
          jump (f (i, false)) (f (j, true)) = 1 := by
      cases h₀ : f (2, false) <;> cases h₁ : f (i, false) <;>
        cases h₂ : f (j, true) <;> simp_all [jump]
    fin_cases i
    · have h₁ := hpair 1
      have h₂ := hpair 2
      have h₃ := hpair 3
      norm_num [Fin.ext_iff] at h₁ h₂ h₃
      norm_num [boundary, compactEdge, Fin.sum_univ_succ]
      omega
    · have h₀ := hpair 0
      have h₂ := hpair 2
      have h₃ := hpair 3
      norm_num [Fin.ext_iff] at h₀ h₂ h₃
      norm_num [boundary, compactEdge, Fin.sum_univ_succ]
      omega
    · exact (hi rfl).elim
    · have h₀ := hpair 0
      have h₁ := hpair 1
      have h₂ := hpair 2
      change jump (f (2, false)) (f (0, true)) +
        jump (f (3, false)) (f (0, true)) = 1 at h₀
      change jump (f (2, false)) (f (1, true)) +
        jump (f (3, false)) (f (1, true)) = 1 at h₁
      change jump (f (2, false)) (f (2, true)) +
        jump (f (3, false)) (f (2, true)) = 1 at h₂
      norm_num [boundary, compactEdge, Fin.sum_univ_succ]
      omega

private theorem boundary_even_of_four_regular {X A : Type} [Fintype X]
    [DecidableEq X] [Fintype A] (g : A → X × X)
    (hregular : ∀ q : X → ℕ,
      (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ v, q v)
    (f : X → Bool) : Even (boundary g f) := by
  let q : X → ℕ := fun v ↦ if f v = true then 1 else 0
  let inside : A → ℕ := fun e ↦
    if f (g e).1 = true ∧ f (g e).2 = true then 1 else 0
  have hform : (∑ e, (q (g e).1 + q (g e).2)) =
      2 * ∑ e, inside e + boundary g f := by
    unfold q inside boundary
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases h₁ : f (g e).1 <;> cases h₂ : f (g e).2 <;> simp [jump, h₁, h₂]
  have htotal : Even (∑ e, (q (g e).1 + q (g e).2)) := by
    rw [hregular q]
    refine ⟨2 * ∑ v, q v, ?_⟩
    omega
  have hin : Even (2 * ∑ e, inside e) := ⟨∑ e, inside e, by omega⟩
  rw [hform, Nat.even_add] at htotal
  exact htotal.mp hin

private theorem compact_expansion_cut {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d : E → V × V)
    (hbase : ∀ f : V → Bool, PathSubtour.Nonconstant f → 4 ≤ boundary d f)
    (t : E → Fin 4 × Fin 4)
    (hports : ∀ v (q : Fin 4 → ℕ),
      (∑ e, ((if (d e).1 = v then q (t e).1 else 0) +
        (if (d e).2 = v then q (t e).2 else 0))) = ∑ p, q p) :
    let G := expansion d t (fun _ ↦ CompactVertex) (fun _ ↦ Fin 14)
      (fun _ ↦ compactEdge) (fun _ ↦ compactPort)
    ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary G f := by
  dsimp only
  let G := expansion d t (fun _ ↦ CompactVertex) (fun _ ↦ Fin 14)
    (fun _ ↦ compactEdge) (fun _ ↦ compactPort)
  have hdegree : ∀ q : (Σ _ : V, CompactVertex) → ℕ,
      (∑ e, (q (G e).1 + q (G e).2)) = 4 * ∑ w, q w := by
    exact expansion_degree d t hports (fun _ ↦ CompactVertex) (fun _ ↦ Fin 14)
      (fun _ ↦ compactEdge) (fun _ ↦ compactPort) (fun _ ↦ compact_degree)
  intro f hf
  have heven := boundary_even_of_four_regular G hdegree f
  by_cases hsplit : ∃ v, PathSubtour.Nonconstant (fun w ↦ f ⟨v, w⟩)
  · obtain ⟨v, hvsplit⟩ := hsplit
    have hlocal := compact_three_cut (fun w ↦ f ⟨v, w⟩) hvsplit
    have hvle : boundary compactEdge (fun w ↦ f ⟨v, w⟩) ≤
        ∑ u, boundary compactEdge (fun w ↦ f ⟨u, w⟩) :=
      Finset.single_le_sum (s := univ)
        (f := fun u ↦ boundary compactEdge (fun w ↦ f ⟨u, w⟩))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ v)
    have hvle' : (∑ e, jump (f ⟨v, (compactEdge e).1⟩)
          (f ⟨v, (compactEdge e).2⟩)) ≤
        ∑ u, ∑ e, jump (f ⟨u, (compactEdge e).1⟩)
          (f ⟨u, (compactEdge e).2⟩) := by
      simpa only [boundary] using hvle
    have hle : boundary compactEdge (fun w ↦ f ⟨v, w⟩) ≤ boundary G f := by
      simp only [G, boundary, Fintype.sum_sum_type, Fintype.sum_sigma,
        expansion, external]
      omega
    obtain ⟨a, ha⟩ := heven
    change 4 ≤ boundary G f
    omega
  · push_neg at hsplit
    let b : V → Bool := fun v ↦ f ⟨v, compactPort 0⟩
    have hconst (v : V) (w : CompactVertex) : f ⟨v, w⟩ = b v := by
      by_cases heq : f ⟨v, w⟩ = b v
      · exact heq
      · exact (hsplit v ⟨w, compactPort 0, heq⟩).elim
    have hb : PathSubtour.Nonconstant b := by
      obtain ⟨⟨u, a⟩, ⟨v, c⟩, huv⟩ := hf
      exact ⟨u, v, fun heq ↦ huv ((hconst u a).trans (heq.trans (hconst v c).symm))⟩
    have heq : boundary G f = boundary d b := by
      simp only [G, boundary, Fintype.sum_sum_type, Fintype.sum_sigma,
        expansion, external]
      simp_rw [hconst]
      simp [jump]
    rw [heq]
    exact hbase b hb

/-- Each port in the cyclic word selects one external incidence of each color. -/
theorem compact_rotation {V : Type} [Fintype V] [DecidableEq V]
    (R : Equiv.Perm (V × Bool)) (hdloop : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : V × Bool ↦ f p.1 ≠ f (R p).1).card) :
    ∃ t : V × Bool → Fin 4 × Fin 4,
      (∀ p, t p = (if p.2 then 1 else 0, if (R p).2 then 3 else 2)) ∧
      let G := expansion (fun p : V × Bool => (p.1, (R p).1)) t
        (fun _ ↦ CompactVertex) (fun _ ↦ Fin 14)
        (fun _ ↦ compactEdge) (fun _ ↦ compactPort)
      (∀ e, (G e).1 ≠ (G e).2) ∧ SubtourFeasible (graphPoint 4 G) ∧
      (∀ i j, graphPoint 4 G i j = 0 ∨ graphPoint 4 G i j = 1 / 2) ∧
      ∀ i j, i.2.2 = j.2.2 → graphPoint 4 G i j = 0 := by
  let d := fun p : V × Bool => (p.1,(R p).1)
  let t := fun p : V × Bool =>
    ((if p.2 then 1 else 0 : Fin 4), (if (R p).2 then 3 else 2 : Fin 4))
  have hports (v : V) (q : Fin 4 → ℕ) :
      (∑ e, ((if (d e).1 = v then q (t e).1 else 0) +
        (if (d e).2 = v then q (t e).2 else 0))) = ∑ p, q p := by
    let f := fun p : V × Bool => if p.1 = v then q (if p.2 then 3 else 2) else 0
    rw [sum_add_distrib]
    change (∑ e, if (d e).1 = v then q (t e).1 else 0) + (∑ e, f (R e)) = _
    rw [Equiv.sum_comp R f]
    simp [d,t,f,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ]
    ring
  let W := Σ _ : V, CompactVertex
  let G := expansion d t (fun _ ↦ CompactVertex) (fun _ ↦ Fin 14)
    (fun _ ↦ compactEdge) (fun _ ↦ compactPort)
  have hGloop : ∀ e, (G e).1 ≠ (G e).2 := by
    exact expansion_loopless d hdloop t (fun _ ↦ CompactVertex) (fun _ ↦ Fin 14)
      (fun _ ↦ compactEdge) (fun _ _ ↦ compact_edge_loopless _) (fun _ ↦ compactPort)
  have hGdegree : ∀ q : W → ℕ,
      (∑ e, (q (G e).1 + q (G e).2)) = 4 * ∑ w, q w := by
    exact expansion_degree d t hports (fun _ ↦ CompactVertex) (fun _ ↦ Fin 14)
      (fun _ ↦ compactEdge) (fun _ ↦ compactPort) (fun _ ↦ compact_degree)
  have hcutd : ∀ f : V → Bool, PathSubtour.Nonconstant f → 4 ≤ boundary d f := by
    intro f hf
    refine (h4 f hf).trans_eq ?_
    rw [card_filter]
    apply sum_congr rfl
    intro p _
    by_cases he : f p.1 = f (R p).1 <;> simp [jump,d,he]
  have hGcut : ∀ f : W → Bool, PathSubtour.Nonconstant f → 4 ≤ boundary G f :=
    compact_expansion_cut d hcutd t hports
  have hy : SubtourFeasible (graphPoint 4 G) :=
    graphPoint_feasible 4 (by omega) G hGloop hGdegree hGcut
  have hGcolor (e) : (G e).1.2.2 = false ∧ (G e).2.2.2 = true := by
    rcases e with e | ⟨v,e⟩
    · change (compactPort (t e).1).2 = false ∧ (compactPort (t e).2).2 = true
      cases h : e.2 <;> cases h' : (R e).2 <;> simp [t,h,h',compactPort]
    · exact compact_edge_bipartite e
  have hextinj : Function.Injective
      (fun e : V × Bool ↦ external d t (fun _ ↦ compactPort) e) := by
    intro e f hef
    have hbase : (d e).1 = (d f).1 := congrArg Sigma.fst (congrArg Prod.fst hef)
    have hport : compactPort (t e).1 = compactPort (t f).1 := by
      exact congrArg Sigma.snd (congrArg Prod.fst hef)
    refine Prod.ext (show e.1 = f.1 from hbase) ?_
    have hslot := compact_port_injective hport
    cases ha : e.2 <;> cases hb : f.2 <;> simp [t,ha,hb] at hslot ⊢
  have hGinj : Function.Injective G := by
    rintro (e | ⟨v, e⟩) (f | ⟨w, f⟩) hef
    · exact congrArg Sum.inl (hextinj hef)
    · have h₁ : (d e).1 = w := congrArg Sigma.fst (congrArg Prod.fst hef)
      have h₂ : (d e).2 = w := congrArg Sigma.fst (congrArg Prod.snd hef)
      exact (hdloop e (h₁.trans h₂.symm)).elim
    · have h₁ : v = (d f).1 := congrArg Sigma.fst (congrArg Prod.fst hef)
      have h₂ : v = (d f).2 := congrArg Sigma.fst (congrArg Prod.snd hef)
      exact (hdloop f (h₁.symm.trans h₂)).elim
    · have hvw : v = w := congrArg Sigma.fst (congrArg Prod.fst hef)
      subst w
      have hef' : e = f := compact_edge_unique e f ⟨
        congrArg Sigma.snd (congrArg Prod.fst hef),
        congrArg Sigma.snd (congrArg Prod.snd hef)⟩
      subst f
      rfl
  have hGunique : ∀ e f,
      ((G e).1 = (G f).1 ∧ (G e).2 = (G f).2) ∨
        ((G e).1 = (G f).2 ∧ (G e).2 = (G f).1) → e = f := by
    intro e f hef
    rcases hef with hef | hef
    · exact hGinj (Prod.ext hef.1 hef.2)
    · have hc := congrArg (fun w : W ↦ w.2.2) hef.1
      have hfalse : (G e).1.2.2 = false := (hGcolor e).1
      have htrue : (G f).2.2.2 = true := (hGcolor f).2
      exact (Bool.false_ne_true (hfalse.symm.trans (hc.trans htrue))).elim
  have hhalf : ∀ i j, graphPoint 4 G i j = 0 ∨ graphPoint 4 G i j = 1 / 2 :=
    by
      intro i j
      simpa [show (2 : ℝ) / 4 = 1 / 2 by norm_num] using
        graphPoint_simple 4 G hGloop hGunique i j
  refine ⟨t,fun _ => rfl,hGloop,hy,hhalf,?_⟩
  intro i j hij
  change graphPoint 4 G i j = 0
  unfold graphPoint
  refine mul_eq_zero_of_right _ (sum_eq_zero fun e _ ↦ ?_)
  unfold edgeInd
  have h₁ : ¬ (i = (G e).1 ∧ j = (G e).2) := by
    rintro ⟨rfl, rfl⟩
    exact Bool.false_ne_true ((hGcolor e).1.symm.trans (hij.trans (hGcolor e).2))
  have h₂ : ¬ (i = (G e).2 ∧ j = (G e).1) := by
    rintro ⟨rfl, rfl⟩
    exact Bool.false_ne_true ((hGcolor e).1.symm.trans (hij.symm.trans (hGcolor e).2))
  simp [h₁, h₂]

#print axioms compact_rotation

end

end RailBridge.Join
