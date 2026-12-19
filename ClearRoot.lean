import TriangleSpacingGraph
import TriangleDistinct

/-!
# Clear root edges

A clear root edge is not in a triangle and not in a square.
This local condition gives separation for each edge not in `D` with different marks.
-/

namespace CutParityLaw.Triangles

open RailBridge.Subdivision

noncomputable section

variable {V : Type} {G : SimpleGraph V}

/-- The root edge `r` is not in a triangle and not in a square of `G`. -/
def ClearRoot (G : SimpleGraph V) (r : ↥G.edgeSet) : Prop :=
  ∀ x y a b, r.val = s(x, y) → G.Adj x a → a ≠ y → G.Adj y b → b ≠ x →
    a ≠ b ∧ ¬ G.Adj a b

/-- A graph with no triangle and no square has a clear root at each edge. -/
theorem clear_root_of_girth
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hfour : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False)
    (r : ↥G.edgeSet) :
    ClearRoot G r := by
  intro x y a b hr hxa hay hyb hbx
  have hxy : G.Adj x y := by
    have hmem : s(x, y) ∈ G.edgeSet := hr ▸ r.2
    exact G.mem_edgeSet.mp hmem
  constructor
  · rintro rfl
    exact htri x y a hxy hyb hxa.symm
  · intro hab
    exact hfour x a b y hxa hab hyb.symm hxy.symm hbx.symm hay

/-- A clear root edge gives separation for each edge not in `D` with different marks. -/
theorem clear_root_separate [DecidableEq V]
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    {D : Finset ↥G.edgeSet} {r i : ↥G.edgeSet}
    (hclear : ClearRoot G r)
    (hD : Matching R D)
    (hir : i ≠ r) (hrD : r ∉ D) (hiD : i ∉ D)
    (hdist : (mark R D (i, false)).1 ≠ (mark R D (i, true)).1) :
    separate R D r i := by
  have hlink : ∀ (b c : Bool), (mark R D (i, b)).1 = (mark R D (r, c)).1 →
      (d (i, b)).fst = (d (r, c)).fst ∨
        (G.Adj (d (r, c)).fst (d (i, b)).fst ∧
          (mark R D (i, b)).1.val = s((d (r, c)).fst, (d (i, b)).fst)) := by
    intro b c hm
    have hp : (d (i, b)).fst = (d (mark R D (i, b))).fst :=
      (hsame _ _).mp (same_mark R D (i, b))
    have hq : (d (r, c)).fst = (d (mark R D (r, c))).fst :=
      (hsame _ _).mp (same_mark R D (r, c))
    have hedge : (d (mark R D (i, b))).edge = (d (mark R D (r, c))).edge := by
      rw [he, he, hm]
    rcases (G.dart_edge_eq_iff _ _).mp hedge with hd | hd
    · left
      rw [hp, hd, ← hq]
    · right
      have hsnd : (d (i, b)).fst = (d (mark R D (r, c))).snd := by
        rw [hp, hd]
        rfl
      refine ⟨?_, ?_⟩
      · rw [hq, hsnd]
        exact (d (mark R D (r, c))).adj
      · rw [hq, hsnd, hm, ← he (mark R D (r, c))]
        rfl
  by_contra hsep
  have hhit : ∀ b : Bool, ∃ c : Bool, (mark R D (i, b)).1 = (mark R D (r, c)).1 := by
    intro b
    by_contra hb
    exact hsep ⟨b, fun c hc => hb ⟨c, hc⟩⟩
  obtain ⟨c₀, hm₀⟩ := hhit false
  obtain ⟨c₁, hm₁⟩ := hhit true
  have hcne : c₀ ≠ c₁ := by
    intro hc
    subst hc
    exact hdist (hm₀.trans hm₁.symm)
  have hc₁ : c₁ = !c₀ := Bool.eq_not_of_ne hcne.symm
  have hr_snd : (d (r, c₁)).fst = (d (r, c₀)).snd := by
    rw [hc₁, ht (r, c₀)]
    rfl
  have hr_val : r.val = s((d (r, c₀)).fst, (d (r, c₁)).fst) := by
    rw [hr_snd, ← he (r, c₀)]
    rfl
  have hi_snd : (d (i, true)).fst = (d (i, false)).snd := by
    have ht0 : d (i, true) = (d (i, false)).symm := by
      simpa using ht (i, false)
    rw [ht0]
    rfl
  have hi_val : i.val = s((d (i, false)).fst, (d (i, true)).fst) := by
    rw [hi_snd, ← he (i, false)]
    rfl
  have hi_adj : G.Adj (d (i, false)).fst (d (i, true)).fst := by
    rw [hi_snd]
    exact (d (i, false)).adj
  rcases hlink false c₀ hm₀ with h₀ | ⟨hadj₀, hedge₀⟩ <;>
    rcases hlink true c₁ hm₁ with h₁ | ⟨hadj₁, _⟩
  · apply hir
    apply Subtype.ext
    rw [hi_val, h₀, h₁, hr_val]
  · have hadj_xv : G.Adj (d (r, c₀)).fst (d (i, true)).fst := h₀ ▸ hi_adj
    exact (hclear _ _ _ _ hr_val hadj_xv hadj₁.ne.symm hadj₁ hadj_xv.ne.symm).1 rfl
  · have hadj_yu : G.Adj (d (r, c₁)).fst (d (i, false)).fst := (h₁ ▸ hi_adj).symm
    exact (hclear _ _ _ _ hr_val hadj₀ hadj_yu.ne.symm hadj_yu hadj₀.ne.symm).1 rfl
  · have hm₀_mem : (mark R D (i, false)).1 ∈ D := mark_mem hD (i, false)
    have hu_ne_y : (d (i, false)).fst ≠ (d (r, c₁)).fst := by
      intro heq
      have hmr : (mark R D (i, false)).1 = r := by
        apply Subtype.ext
        rw [hedge₀, heq, hr_val]
      exact hrD (hmr ▸ hm₀_mem)
    have hv_ne_x : (d (i, true)).fst ≠ (d (r, c₀)).fst := by
      intro heq
      have hmi : (mark R D (i, false)).1 = i := by
        apply Subtype.ext
        rw [hedge₀, ← heq, Sym2.eq_swap, hi_val]
      exact hiD (hmi ▸ hm₀_mem)
    exact (hclear _ _ _ _ hr_val hadj₀ hu_ne_y hadj₁ hv_ne_x).2 hi_adj

#print axioms clear_root_of_girth
#print axioms clear_root_separate

end
end CutParityLaw.Triangles

namespace CutParityLaw.Triangles

open SimpleGraph

noncomputable section

variable {V : Type} {G : SimpleGraph V}

private theorem edge_endpoints
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    {e : ↥G.edgeSet} {u v : V} (hev : e.val = s(u, v)) :
    ((d (e, false)).fst = u ∧ (d (e, true)).fst = v) ∨
      ((d (e, false)).fst = v ∧ (d (e, true)).fst = u) := by
  have hsnd : (d (e, true)).fst = (d (e, false)).snd := by
    have hflip : d (e, true) = (d (e, false)).symm := by
      simpa using ht (e, false)
    rw [hflip]
    rfl
  have hedge : s((d (e, false)).fst, (d (e, true)).fst) = s(u, v) := by
    rw [hsnd, ← hev, ← he (e, false)]
    rfl
  exact Sym2.eq_iff.mp hedge

private theorem fst_eq_or_of_edge
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    {e : ↥G.edgeSet} {u v : V} (hev : e.val = s(u, v)) (k : Bool) :
    (d (e, k)).fst = u ∨ (d (e, k)).fst = v := by
  rcases edge_endpoints d he ht hev with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> cases k
  · exact Or.inl h0
  · exact Or.inr h1
  · exact Or.inr h0
  · exact Or.inl h1

private theorem exists_third_neighbor [∀ v, Fintype (G.neighborSet v)]
    (hg : G.IsRegularOfDegree 3) {x y z : V}
    (hyz : y ≠ z) :
    ∃ w : V, G.Adj x w ∧ w ≠ y ∧ w ≠ z := by
  classical
  have hlt : ({y, z} : Finset V).card < (G.neighborFinset x).card := by
    rw [Finset.card_pair hyz, G.card_neighborFinset_eq_degree, hg x]
    omega
  have hns : ¬ G.neighborFinset x ⊆ ({y, z} : Finset V) := fun h =>
    Nat.not_lt_of_ge (Finset.card_le_card h) hlt
  obtain ⟨w, hw, hwnot⟩ := Finset.not_subset.mp hns
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
  exact ⟨w, (G.mem_neighborFinset x w).mp hw, hwnot.1, hwnot.2⟩

/-- In a cubic simple graph, `RootShortFree d r` gives `ClearRoot G r`. -/
theorem RootShortFree.clear [∀ v, Fintype (G.neighborSet v)]
    (hg : G.IsRegularOfDegree 3)
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (r : ↥G.edgeSet)
    (hs : RootShortFree d r) :
    ClearRoot G r := by
  intro x y a b hr hxa hay hyb hbx
  have hxy : G.Adj x y := G.mem_edgeSet.mp (hr ▸ r.2)
  have hrend : ∃ cx cy : Bool, (d (r, cx)).fst = x ∧ (d (r, cy)).fst = y := by
    rcases edge_endpoints d he ht hr with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨false, true, h0, h1⟩
    · exact ⟨true, false, h1, h0⟩
  obtain ⟨cx, cy, hcx, hcy⟩ := hrend
  constructor
  · rintro rfl
    let i : ↥G.edgeSet := ⟨s(x, a), G.mem_edgeSet.mpr hxa⟩
    have hi_val : i.val = s(x, a) := rfl
    have hir : i ≠ r := by
      intro h
      have hsEq : s(x, a) = s(x, y) := (congrArg Subtype.val h).trans hr
      rcases Sym2.eq_iff.mp hsEq with ⟨_, h1⟩ | ⟨h0, _⟩
      · exact hay h1
      · exact hxy.ne h0
    obtain ⟨k, hk⟩ := hs i hir
    rcases fst_eq_or_of_edge d he ht hi_val k with hkx | hka
    · obtain ⟨w, hxw, hwy, hwa⟩ := exists_third_neighbor hg (x := x) hay.symm
      let p : ↥G.edgeSet × Bool := d.symm ⟨(x, w), hxw⟩
      have hdp : d p = ⟨(x, w), hxw⟩ := d.apply_symm_apply _
      have hp_val : p.1.val = s(x, w) := by
        rw [← he p, hdp]
        rfl
      have hpfst : (d p).fst = (d (i, k)).fst := by
        rw [hdp, hkx]
      have hpi : p.1 ≠ i := by
        intro h
        have hsEq : s(x, w) = s(x, a) := hp_val.symm.trans (congrArg Subtype.val h)
        rcases Sym2.eq_iff.mp hsEq with ⟨_, h1⟩ | ⟨h0, _⟩
        · exact hwa h1
        · exact hxa.ne h0
      have hpr : p.1 ≠ r := by
        intro h
        have hsEq : s(x, w) = s(x, y) := (hp_val.symm.trans (congrArg Subtype.val h)).trans hr
        rcases Sym2.eq_iff.mp hsEq with ⟨_, h1⟩ | ⟨h0, _⟩
        · exact hwy h1
        · exact hxy.ne h0
      exact (hk cx p hpfst hpi hpr).1 (by rw [hdp, hcx])
    · let p : ↥G.edgeSet × Bool := d.symm ⟨(a, y), hyb.symm⟩
      have hdp : d p = ⟨(a, y), hyb.symm⟩ := d.apply_symm_apply _
      have hp_val : p.1.val = s(a, y) := by
        rw [← he p, hdp]
        rfl
      have hpfst : (d p).fst = (d (i, k)).fst := by
        rw [hdp, hka]
      have hpi : p.1 ≠ i := by
        intro h
        have hsEq : s(a, y) = s(x, a) := hp_val.symm.trans (congrArg Subtype.val h)
        rcases Sym2.eq_iff.mp hsEq with ⟨h0, _⟩ | ⟨_, h1⟩
        · exact hbx h0
        · exact hxy.ne.symm h1
      have hpr : p.1 ≠ r := by
        intro h
        have hsEq : s(a, y) = s(x, y) := (hp_val.symm.trans (congrArg Subtype.val h)).trans hr
        rcases Sym2.eq_iff.mp hsEq with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact hbx h0
        · exact hay h0
      exact (hk cy p hpfst hpi hpr).2 (by rw [hdp, hcy])
  · intro hab
    let i : ↥G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
    have hi_val : i.val = s(a, b) := rfl
    have hir : i ≠ r := by
      intro h
      have hsEq : s(a, b) = s(x, y) := (congrArg Subtype.val h).trans hr
      rcases Sym2.eq_iff.mp hsEq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact hxa.ne.symm h0
      · exact hay h0
    obtain ⟨k, hk⟩ := hs i hir
    rcases fst_eq_or_of_edge d he ht hi_val k with hka | hkb
    · let p : ↥G.edgeSet × Bool := d.symm ⟨(a, x), hxa.symm⟩
      have hdp : d p = ⟨(a, x), hxa.symm⟩ := d.apply_symm_apply _
      have hp_val : p.1.val = s(a, x) := by
        rw [← he p, hdp]
        rfl
      have hpfst : (d p).fst = (d (i, k)).fst := by
        rw [hdp, hka]
      have hpi : p.1 ≠ i := by
        intro h
        have hsEq : s(a, x) = s(a, b) := hp_val.symm.trans (congrArg Subtype.val h)
        rcases Sym2.eq_iff.mp hsEq with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact hbx.symm h1
        · exact hxa.ne h1
      have hpr : p.1 ≠ r := by
        intro h
        have hsEq : s(a, x) = s(x, y) := (hp_val.symm.trans (congrArg Subtype.val h)).trans hr
        rcases Sym2.eq_iff.mp hsEq with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact hxa.ne.symm h0
        · exact hay h0
      exact (hk cx p hpfst hpi hpr).2 (by rw [hdp, hcx])
    · let p : ↥G.edgeSet × Bool := d.symm ⟨(b, y), hyb.symm⟩
      have hdp : d p = ⟨(b, y), hyb.symm⟩ := d.apply_symm_apply _
      have hp_val : p.1.val = s(b, y) := by
        rw [← he p, hdp]
        rfl
      have hpfst : (d p).fst = (d (i, k)).fst := by
        rw [hdp, hkb]
      have hpi : p.1 ≠ i := by
        intro h
        have hsEq : s(b, y) = s(a, b) := hp_val.symm.trans (congrArg Subtype.val h)
        rcases Sym2.eq_iff.mp hsEq with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact hyb.ne h1
        · exact hay.symm h1
      have hpr : p.1 ≠ r := by
        intro h
        have hsEq : s(b, y) = s(x, y) := (hp_val.symm.trans (congrArg Subtype.val h)).trans hr
        rcases Sym2.eq_iff.mp hsEq with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact hbx h0
        · exact hyb.ne.symm h0
      exact (hk cy p hpfst hpi hpr).2 (by rw [hdp, hcy])

#print axioms RootShortFree.clear

end

end CutParityLaw.Triangles
