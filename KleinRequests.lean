import KleinWalks

/-!
# Prescribed sides in three rows

A translation can meet two requests on arbitrary sides.
It can meet three requests if their sides are distinct.
Use one translation on each group of cycles. The remaining
cycles can keep their initial colors and doubled sides.
-/

namespace RailBridge.CapWord.Klein

open Finset Binary Subdivision Subdivision.LineCore FractionalCuts RailMixture TSPRealTours

private theorem two : ∀ a b : Tint, ∀ r s : Fin 3, ∃ t : Tint, ∃ d : Fin 3,
    0 < useSide (a + t) d r ∧ 0 < useSide (b + t) d s := by
  decide +kernel

/-- Each request is a side and the row that must use it.
Only three requests on distinct sides need individual choices of doubles. -/
theorem requests {I : Type} [DecidableEq I] (c : I → Tint) (D : Finset (I × Fin 3))
    (hs : D.card ≤ 3) (hi : D.card = 3 → Set.InjOn Prod.fst (D : Set (I × Fin 3))) :
    ∃ (t : Tint) (b : I → Fin 3), ∀ q ∈ D, 0 < useSide (c q.1 + t) (b q.1) q.2 := by
  by_cases h : D.card = 2
  · obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp h
    obtain ⟨t,d,h₁,h₂⟩ := two (c u.1) (c v.1) u.2 v.2
    refine ⟨t,fun _ => d,?_⟩
    simpa using And.intro h₁ h₂
  have hinj : Set.InjOn Prod.fst (D : Set (I × Fin 3)) := by
    by_cases h₃ : D.card = 3
    · exact hi h₃
    exact fun _ hu _ hv _ => card_le_one.mp (show D.card ≤ 1 by omega) _ hu _ hv
  have pick (p : I) : ∃ r, ∀ j, (p,j) ∈ D → j = r := by
    by_cases he : ∃ s, (p,s) ∈ D
    · obtain ⟨s,hs⟩ := he
      exact ⟨s,fun j hj => congrArg Prod.snd (hinj hj hs rfl)⟩
    exact ⟨0,fun j hj => (he ⟨j,hj⟩).elim⟩
  choose b hb using pick
  let A := D.image fun q => c q.1 + color q.2
  have hex : ∃ t, t ∉ A := by
    apply Classical.byContradiction
    intro hn
    push_neg at hn
    have he : A = univ := eq_univ_of_forall hn
    have ha : A.card ≤ 3 := card_image_le.trans hs
    rw [he] at ha
    exact (by decide : ¬ (univ : Finset Tint).card ≤ 3) ha
  obtain ⟨t,ht⟩ := hex
  refine ⟨t,b,?_⟩
  rintro ⟨p,r⟩ hr
  change 0 < useSide (c p + t) (b p) r
  refine Nat.pos_of_ne_zero ?_
  rw [Ne,side_zero]
  rintro (he | ⟨_,hn⟩)
  · apply ht
    refine mem_image.mpr ⟨(p,r),hr,?_⟩
    change c p + color r = t
    rw [he,add_comm (color r),add_cancel]
  exact hn (hb p r hr)

#print axioms requests

variable {E K : Type} [Fintype E] [DecidableEq E]
    {R : Equiv.Perm (E × Bool)}
    (group : E × Bool → Option K) (D : K → Finset ((E × Bool) × Fin 3))
    (hg : ∀ p, group p = group (R p))
    (hd : ∀ k q, q ∈ D k → group q.1 = some k)
    (hs : ∀ k, (D k).card ≤ 3)
    (hi : ∀ k, (D k).card = 3 → Set.InjOn Prod.fst (D k : Set ((E × Bool) × Fin 3)))

include hg hd hs hi

/-- A prescribed cycle has group none. On the other cycles, assign at
most three requests per group. Each row need only connect on the
prescribed sides and its own requested sides. -/
theorem cover_of_requests (hR : ∀ p, p.1 ≠ (R p).1)
    {z : E → Tint} (hz : ∀ e, z e ≠ 0)
    (x : E × Bool → Tint) (hx : ∀ p, x p + x (R.symm p) = z p.1)
    (b : E × Bool → Fin 3)
    (hc : ∀ r (g : E → Bool),
      (∀ p, group p = none → 0 < useSide (x p) (b p) r → g p.1 = g (R p).1) →
      (∀ k p, (p,r) ∈ D k → g p.1 = g (R p).1) → ∀ e f, g e = g f) :
    SplitCover R 1 := by
  choose t d htd using fun k => requests x (D k) (hs k) (hi k)
  let shift : Option K → Tint := fun j => j.elim 0 t
  let c := fun p => x p + shift (group p)
  let a := fun p => (group p).elim (b p) (fun k => d k p)
  refine realize hR hz c ?_ a ?_
  · intro p
    unfold c
    rw [hg (R.symm p),Equiv.apply_symm_apply,add_add_add_comm,twice,add_zero,hx]
  intro r g he
  refine hc r g ?_ ?_
  · intro p hp hu
    exact he _ (by simpa [c,a,hp,shift] using hu)
  intro k p hp
  have hm : group p = some k := hd k (p,r) hp
  exact he _ (by simpa [c,a,hm,shift] using htd k (p,r) hp)

#print axioms cover_of_requests

/-- Contract the triangles. If each row has a spanning tree with
at most three requests per group, the flow suffices. Two trees
can share a side in a group with at most two requests. -/
theorem walks_of_requests [Nontrivial E] {V : Type} [Fintype V] [DecidableEq V]
    (ht : ∀ p ∈ trianglePorts R, group p = none)
    (hc : ∀ r : Fin 3, ∀ g : E → Bool,
      (∀ p ∈ trianglePorts R, g p.1 = g (R p).1) →
      (∀ k p, (p,r) ∈ D k → g p.1 = g (R p).1) → ∀ e f, g e = g f)
    (r : V) (L : E → List V) (hd' : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hl : ∀ v, ∃ e, v ∈ L e) (hn : ∀ e, 1 ≤ (L e).length)
    {x : V → V → ℝ} (hfe : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = (∑ e, line c (L e)) + portSum r L R c / 2)
    (hf : KleinFlow R) : ThreeWalks x := by
  have h4 := CyclePorts.four_of_feasible R r L hd' hl hn hfe hv
  have hR := CyclePorts.loopless_of_four R h4
  obtain ⟨z,c,hz,hz'⟩ := potentials.mp hf
  have ha (p) : c p ≠ c (R p) := by
    intro he
    have hm := hz' (R p)
    rw [Equiv.symm_apply_apply,he,twice] at hm
    exact hz _ hm.symm
  obtain ⟨u,hu,ht'⟩ := triangle_shift c ha
  let y := fun p => c p + u p
  have hy (p) : y p + y (R.symm p) = z p.1 := by
    unfold y
    rw [hu (R.symm p),Equiv.apply_symm_apply,add_add_add_comm,twice,add_zero,hz']
  have hc' (p) : y p ≠ y (R p) := by
    simpa only [y,hu p,ne_eq,add_left_inj] using ha p
  have hs' : SplitCover R 1 := by
    refine cover_of_requests group D hg hd hs hi hR hz y hy (fun _ => 0) ?_
    intro j g he
    exact hc j g (triangle_links hc' ht' (fun _ => 0) j (fun p hp => he p (ht p hp)))
  have hw := walk_budget_of_split hl hn hR hfe hv hs'
  simpa [ThreeWalks] using CyclePorts.exact_of_budget r L R hfe hv (by decide : 0 < 1) hw

#print axioms walks_of_requests

end RailBridge.CapWord.Klein
