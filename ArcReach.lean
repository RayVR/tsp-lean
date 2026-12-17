import ArcConnection
import Mathlib.Combinatorics.SimpleGraph.Path

namespace TourDecomposition

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Two different vertices are adjacent if an arc connects them. -/
def arcAdj (G : Finset (V × V)) (u v : V) : Prop :=
  u ≠ v ∧ ((u,v) ∈ G ∨ (v,u) ∈ G)

instance arcAdjDecidable (G : Finset (V × V)) (u v : V) :
    Decidable (arcAdj G u v) := by
  unfold arcAdj
  infer_instance

omit [DecidableEq V] [Fintype V] in
private theorem arcAdj_symm {G : Finset (V × V)} {u v : V} :
    arcAdj G u v → arcAdj G v u := by
  rintro ⟨hne,h⟩
  exact ⟨hne.symm,h.symm⟩

/-- This simple graph removes the arc directions. -/
def arcGraph (G : Finset (V × V)) : SimpleGraph V where
  Adj := arcAdj G
  symm _ _ := arcAdj_symm
  loopless _ h := h.1 rfl

/-- One step adds the arc neighbors of the current set. -/
def reachStep (G : Finset (V × V)) (S : Finset V) : Finset V :=
  (S ∪ (G.filter fun e => e.1 ∈ S).image Prod.snd) ∪
    (G.filter fun e => e.2 ∈ S).image Prod.fst

omit [Fintype V] in
private theorem mem_reachStep {G : Finset (V × V)} {S : Finset V} {v : V} :
    v ∈ reachStep G S ↔ v ∈ S ∨ ∃ u ∈ S, arcAdj G u v := by
  simp only [reachStep,mem_union,mem_image,mem_filter]
  constructor
  · intro h
    rcases h with (hv|hf)|hb
    · exact Or.inl hv
    · obtain ⟨e,⟨heG,heS⟩,hev⟩ := hf
      subst v
      by_cases h : e.1 = e.2
      · exact Or.inl (h ▸ heS)
      · exact Or.inr ⟨e.1,heS,h,Or.inl heG⟩
    · obtain ⟨e,⟨heG,heS⟩,hev⟩ := hb
      subst v
      by_cases h : e.2 = e.1
      · exact Or.inl (h ▸ heS)
      · exact Or.inr ⟨e.2,heS,h,Or.inr heG⟩
  · rintro (hv|⟨u,hu,hne,hG⟩)
    · exact Or.inl (Or.inl hv)
    · rcases hG with huv|hvu
      · exact Or.inl (Or.inr ⟨(u,v),⟨huv,hu⟩,rfl⟩)
      · exact Or.inr ⟨(v,u),⟨hvu,hu⟩,rfl⟩

/-- This set contains the vertices with a path of at most `n` steps. -/
def reachWithin (G : Finset (V × V)) (u : V) : Nat → Finset V
  | 0 => {u}
  | n + 1 => reachStep G (reachWithin G u n)

/-- This test uses at most the number of vertices as steps. -/
def reaches (G : Finset (V × V)) (u v : V) : Prop :=
  v ∈ reachWithin G u (Fintype.card V)

instance reachesDecidable (G : Finset (V × V)) (u v : V) :
    Decidable (reaches G u v) := by
  unfold reaches
  infer_instance

omit [Fintype V] in
private theorem mem_reachWithin_succ {G : Finset (V × V)} {u v : V} {n : Nat}
    (h : v ∈ reachWithin G u n) : v ∈ reachWithin G u (n + 1) := by
  change v ∈ reachStep G (reachWithin G u n)
  unfold reachStep
  exact mem_union_left _ (mem_union_left _ h)

omit [Fintype V] in
private theorem mem_reachWithin_mono {G : Finset (V × V)} {u v : V} {n m : Nat}
    (h : v ∈ reachWithin G u n) (hnm : n ≤ m) : v ∈ reachWithin G u m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact mem_reachWithin_succ ih

omit [Fintype V] in
private theorem mem_reachWithin_adj {G : Finset (V × V)} {u x y : V} {n : Nat}
    (hx : x ∈ reachWithin G u n) (hxy : arcAdj G x y) :
    y ∈ reachWithin G u (n + 1) := by
  change y ∈ reachStep G (reachWithin G u n)
  exact mem_reachStep.mpr (Or.inr ⟨x,hx,hxy⟩)

omit [Fintype V] in
private theorem walk_mem_reachWithin_add {G : Finset (V × V)} {u : V} :
    ∀ {x y : V} (p : (arcGraph G).Walk x y) (n : Nat),
      x ∈ reachWithin G u n → y ∈ reachWithin G u (n + p.length) := by
  intro x y p
  induction p with
  | nil =>
      intro n hx
      simpa using hx
  | @cons x y z h p ih =>
      intro n hx
      have hy : y ∈ reachWithin G u (n + 1) := by
        exact mem_reachWithin_adj hx h
      have hz := ih (n + 1) hy
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz

omit [Fintype V] in
private theorem mem_reachWithin_reachable {G : Finset (V × V)} {u v : V} {n : Nat}
    (h : v ∈ reachWithin G u n) : (arcGraph G).Reachable u v := by
  induction n generalizing v with
  | zero =>
      have hvu : v = u := by simpa [reachWithin] using h
      subst v
      exact ⟨SimpleGraph.Walk.nil⟩
  | succ n ih =>
      change v ∈ reachStep G (reachWithin G u n) at h
      rcases mem_reachStep.mp h with h|h
      · exact ih h
      · obtain ⟨x,hx,hxv⟩ := h
        have ha : (arcGraph G).Adj x v := hxv
        exact (ih hx).trans ha.reachable

private theorem reachable_mem_reaches {G : Finset (V × V)} {u v : V}
    (h : (arcGraph G).Reachable u v) : reaches G u v := by
  obtain ⟨p⟩ := h
  let q := p.toPath
  have hu : u ∈ reachWithin G u 0 := by simp [reachWithin]
  have hv : v ∈ reachWithin G u q.val.length := by
    simpa [q] using walk_mem_reachWithin_add (G := G) q.val 0 hu
  exact mem_reachWithin_mono hv (Nat.le_of_lt q.property.length_lt)

theorem reaches_iff_reachable {G : Finset (V × V)} {u v : V} :
    reaches G u v ↔ (arcGraph G).Reachable u v := by
  constructor
  · exact mem_reachWithin_reachable
  · exact reachable_mem_reaches

omit [DecidableEq V] [Fintype V] in
private theorem walk_agrees {G : Finset (V × V)} {f : V → Bool}
    (hf : respects G f) : ∀ {u v : V}, (arcGraph G).Walk u v → f u = f v := by
  intro u v p
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
      have huv : f u = f v := by
        rcases h.2 with huv|hvu
        · exact hf (u,v) huv
        · exact (hf (v,u) hvu).symm
      exact huv.trans ih

private theorem reaches_edge_iff {G : Finset (V × V)} {u x y : V}
    (hxy : (x,y) ∈ G) : reaches G u x ↔ reaches G u y := by
  rw [reaches_iff_reachable,reaches_iff_reachable]
  by_cases h : x = y
  · subst y
    rfl
  · have ha : (arcGraph G).Adj x y := ⟨h,Or.inl hxy⟩
    exact ⟨fun hx => hx.trans ha.reachable,
      fun hy => hy.trans ha.symm.reachable⟩

/-- Reachability is equivalent to agreement in all applicable Boolean color assignments. -/
theorem reaches_iff_agrees {G : Finset (V × V)} {u v : V} :
    reaches G u v ↔ ∀ f : V → Bool, respects G f → f u = f v := by
  constructor
  · intro h f hf
    obtain ⟨p⟩ := reaches_iff_reachable.mp h
    exact walk_agrees hf p
  · intro h
    let f := fun w => decide (reaches G u w)
    have hf : respects G f := by
      intro e he
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq]
      exact reaches_edge_iff he
    have hu : f u = true := by
      simp only [f,decide_eq_true_eq]
      apply reaches_iff_reachable.mpr
      exact ⟨SimpleGraph.Walk.nil⟩
    have huv := h f hf
    have : f v = true := huv.symm.trans hu
    simpa only [f,decide_eq_true_eq] using this

/-- This executable set calculates the correct boundary signature. -/
def signatureTest (B : Finset V) (G : Finset (V × V)) : Finset (V × V) :=
  B.biUnion fun u => (B ∩ reachWithin G u (Fintype.card V)).image fun v => (u,v)

theorem signatureTest_eq_signature (B : Finset V) (G : Finset (V × V)) :
    signatureTest B G = signature B G := by
  ext e
  rcases e with ⟨x,y⟩
  constructor
  · intro h
    simp only [signatureTest,mem_biUnion,mem_image,mem_inter,Prod.mk.injEq] at h
    obtain ⟨u,hu,v,⟨hv,hreach⟩,hux,hvy⟩ := h
    subst u
    subst v
    exact mem_signature.mpr ⟨hu,hv,reaches_iff_agrees.mp hreach⟩
  · intro h
    obtain ⟨h₁,h₂,hc⟩ := mem_signature.mp h
    simp only [signatureTest,mem_biUnion,mem_image,mem_inter,Prod.mk.injEq]
    exact ⟨x,h₁,y,⟨h₂,reaches_iff_agrees.mpr hc⟩,rfl,rfl⟩

/-- This Boolean test determines connectivity. -/
def connectedTest (G : Finset (V × V)) : Bool :=
  decide (∀ u ∈ (univ : Finset V), reachWithin G u (Fintype.card V) = univ)

theorem connectedTest_eq_true {G : Finset (V × V)} :
    connectedTest G = true ↔ connected G := by
  rw [connectedTest,decide_eq_true_eq]
  constructor
  · intro h f hf u v
    apply reaches_iff_agrees.mp _ f hf
    have hu := h u (mem_univ u)
    change v ∈ reachWithin G u (Fintype.card V)
    rw [hu]
    exact mem_univ v
  · intro h u _
    apply eq_univ_of_forall
    intro v
    exact reaches_iff_agrees.mpr fun f hf => h f hf u v

/-- This Boolean test determines if each cluster component has a boundary vertex. -/
def liveTest (C B : Finset V) (G : Finset (V × V)) : Bool :=
  decide (∀ u ∈ C, (B ∩ reachWithin G u (Fintype.card V)).Nonempty)

theorem liveTest_eq_true {C B : Finset V} {G : Finset (V × V)} :
    liveTest C B G = true ↔ live C B G := by
  rw [liveTest,decide_eq_true_eq]
  constructor
  · intro h f hf b hb u hu
    obtain ⟨v,hv⟩ := h u hu
    obtain ⟨hv,huv⟩ := mem_inter.mp hv
    exact (reaches_iff_agrees.mp huv f hf).trans (hb v hv)
  · intro h u hu
    by_contra hn
    have hn' : ∀ v ∈ B, ¬ reaches G u v := by
      intro v hv huv
      apply hn
      exact ⟨v,mem_inter.mpr ⟨hv,huv⟩⟩
    let f := fun v => decide (reaches G u v)
    have hf : respects G f := by
      intro e he
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq]
      exact reaches_edge_iff he
    have hB : ∀ v ∈ B, f v = false := by
      intro v hv
      simp only [f,decide_eq_false_iff_not]
      exact hn' v hv
    have hC := h f hf false hB u hu
    have hu' : f u = true := by
      simp only [f,decide_eq_true_eq]
      apply reaches_iff_reachable.mpr
      exact ⟨SimpleGraph.Walk.nil⟩
    simp [hu'] at hC

#print axioms reaches_iff_reachable
#print axioms reaches_iff_agrees
#print axioms signatureTest_eq_signature
#print axioms connectedTest_eq_true
#print axioms liveTest_eq_true

end TourDecomposition
