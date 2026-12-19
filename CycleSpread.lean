import CycleBall
import GraphBoundary

/-!
# Six cycles with ports on both sides of a cut

Remove the doubled edges from one side of the cut in the quotient.
The active vertices have degree two or more.
If five or fewer cycles have both colors, some vertex has four or more active neighbors.
The ball of radius two then forces four full vertices on each side.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} {k : ℕ} [DecidableEq V] [DecidableEq E]
    (p : (E × Bool) ≃ (V × Fin k))

/-- The other vertex of the edge at a given port. -/
def neighbor (v : V) (i : Fin k) : V :=
  (p ((p.symm (v,i)).1, !(p.symm (v,i)).2)).1

def neighbors (v : V) : Finset V := univ.image (neighbor p v)

omit [DecidableEq E] in
theorem neighbors_symm (v w : V) : w ∈ neighbors p v ↔ v ∈ neighbors p w := by
  suffices h : ∀ v w, w ∈ neighbors p v → v ∈ neighbors p w from ⟨h v w,h w v⟩
  intro u z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  let t := p.symm (u,i)
  refine mem_image.mpr ⟨(p (t.1,!t.2)).2,mem_univ _,?_⟩
  simp [neighbor,t]

variable [Fintype V]

omit [DecidableEq E] [Fintype V] in
theorem rail_distinct (hn : ∀ v, v ∉ neighbors p v) (e : E) :
    (p (e,false)).1 ≠ (p (e,true)).1 := by
  intro he
  apply hn (p (e,false)).1
  refine mem_image.mpr ⟨(p (e,false)).2,mem_univ _,?_⟩
  simpa only [neighbor,Prod.mk.eta,Equiv.symm_apply_apply,Bool.not_false] using he.symm

omit [DecidableEq E] in
theorem full_or_split (g : V × Fin k → Bool) {b : Bool} (v : V) (i : Fin k)
    (hi : g (v,i) = b) :
    v ∈ (univ.filter fun w => ∀ j, g (w,j) = b) ∪
      (univ.filter fun w => ∃ j l, g (w,j) ≠ g (w,l)) := by
  by_cases h : ∀ j, g (v,j) = b
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  push_neg at h
  obtain ⟨j,hj⟩ := h
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,j,i,by rwa [hi]⟩)

variable [NeZero k]

omit [DecidableEq E] in
theorem separated_sites
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (neighbors p v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (g : V × Fin k → Bool) (hr : ∀ e, g (p (e,false)) = g (p (e,true)))
    (hbig : ∀ b : Bool, 4 ≤ (univ.filter fun v => ∀ i, g (v,i) = b).card) :
    6 ≤ (univ.filter fun v => ∃ i j, g (v,i) ≠ g (v,j)).card := by
  let A (b : Bool) := univ.filter fun v => ∀ i, g (v,i) = b
  let X := univ.filter fun v => ∃ i j, g (v,i) ≠ g (v,j)
  have hAB : Disjoint (A true) (A false) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have := ((mem_filter.mp hv).2 0).symm.trans ((mem_filter.mp hw).2 0)
    contradiction
  have hlink (v : V) (i : Fin k) :
      let t := p.symm (v,i)
      g (p (t.1,!t.2)) = g (v,i) := by
    have h (t : E × Bool) : g (p (t.1,!t.2)) = g (p t) := by
      rcases t with ⟨e,b⟩
      cases b
      · exact (hr e).symm
      exact hr e
    simpa only [Equiv.apply_symm_apply] using h (p.symm (v,i))
  have hdis (v : V) (hv : v ∈ A true) : Disjoint (neighbors p v) (A false) := by
    refine disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    let t := p.symm (v,i)
    have h : g (p (t.1,!t.2)) = false := (mem_filter.mp hw').2 (p (t.1,!t.2)).2
    rw [hlink v i,(mem_filter.mp hv).2] at h
    contradiction
  have hx : (A true ∪ A false)ᶜ ⊆ X := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! h
    apply mem_compl.mp hv
    cases hb : g (v,0) with
    | true => exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun i => (h i 0).trans hb⟩)
    | false => exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun i => (h i 0).trans hb⟩)
  exact (hsep _ _ hAB hdis (hbig true) (hbig false)).trans (card_le_card hx)

/-- Every admissible two-color partition of the rails splits six or more sites. -/
theorem six_sites (hk : 4 ≤ k)
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ neighbors p v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (neighbors p v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (M : Finset E)
    (hm : ∀ v, (univ.filter (fun i : Fin k => (p.symm (v,i)).1 ∈ M)).card = k % 2)
    (g : V × Fin k → Bool) (hr : ∀ e, g (p (e,false)) = g (p (e,true)))
    (he : ∀ b : Bool, ∃ v i, g (v,i) = b ∧ (p.symm (v,i)).1 ∉ M)
    (h2 : ∀ b : Bool, ∀ v, (∃ i, g (v,i) = b ∧ (p.symm (v,i)).1 ∉ M) →
      2 ≤ (univ.filter fun i => g (v,i) = b ∧ (p.symm (v,i)).1 ∉ M).card) :
    6 ≤ (univ.filter fun v => ∃ i j, g (v,i) ≠ g (v,j)).card := by
  let A (b : Bool) := univ.filter fun v => ∀ i, g (v,i) = b
  let X := univ.filter fun v => ∃ i j, g (v,i) ≠ g (v,j)
  have hlink (v : V) (i : Fin k) :
      let t := p.symm (v,i)
      g (p (t.1,!t.2)) = g (v,i) := by
    have h (t : E × Bool) : g (p (t.1,!t.2)) = g (p t) := by
      rcases t with ⟨e,b⟩
      cases b
      · exact (hr e).symm
      exact hr e
    simpa only [Equiv.apply_symm_apply] using h (p.symm (v,i))
  by_contra hsmall
  have hx5 : X.card ≤ 5 := Nat.le_of_lt_succ (lt_of_not_ge hsmall)
  have hbig (b : Bool) : 4 ≤ (A b).card := by
    let R (v : V) := univ.filter fun i => g (v,i) = b ∧ (p.symm (v,i)).1 ∉ M
    let U := univ.filter fun v => ∃ i, g (v,i) = b ∧ (p.symm (v,i)).1 ∉ M
    have hU : U.Nonempty := by
      obtain ⟨v,i,h⟩ := he b
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,i,h⟩⟩
    have hsub (v : V) : (R v).image (neighbor p v) ⊆ U ∩ neighbors p v := by
      intro w hw
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hw
      obtain ⟨_,hcol,hd⟩ := mem_filter.mp hi'
      let t := p.symm (v,i)
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(p (t.1,!t.2)).2,
        (hlink v i).trans hcol,?_⟩,mem_image_of_mem _ (mem_univ i)⟩
      change (p.symm (p (t.1,!t.2))).1 ∉ M
      rw [Equiv.symm_apply_apply]
      exact hd
    have hdeg (v : V) : (R v).card ≤ (U ∩ neighbors p v).card := by
      simpa only [card_image_of_injective _ (hi v)] using card_le_card (hsub v)
    have htwo (v : V) (hv : v ∈ U) : 2 ≤ (U ∩ neighbors p v).card :=
      (h2 b v (mem_filter.mp hv).2).trans (hdeg v)
    have h6 : 6 ≤ U.card := by
      by_contra! h
      obtain ⟨v,hv,hd⟩ := hg U hU (by omega)
      exact (by omega : ¬2 ≤ (U ∩ neighbors p v).card) (htwo v hv)
    have hub : U.card ≤ (A b).card + X.card := by
      refine (card_le_card ?_).trans (card_union_le (A b) X)
      intro v hv
      obtain ⟨i,hi',_⟩ := (mem_filter.mp hv).2
      exact full_or_split g v i hi'
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (A b).card)
    have h4 : 4 ≤ (R v).card := by
      have h := card_add_card_compl (univ.filter (fun i => (p.symm (v,i)).1 ∈ M))
      rw [hm,Fintype.card_fin] at h
      have hr : R v = (univ.filter (fun i => (p.symm (v,i)).1 ∈ M))ᶜ := by
        ext i
        simp [R,(mem_filter.mp hv).2]
      rw [hr]
      omega
    have hvU : v ∈ U := by
      obtain ⟨i,hi'⟩ := card_pos.mp (by omega : 0 < (R v).card)
      exact mem_filter.mpr ⟨mem_univ _,i,(mem_filter.mp hi').2⟩
    have hball := ball_card_ge (neighbors p) (neighbors_symm p) hn hg U htwo hvU
    have := hdeg v
    omega
  exact hsmall (separated_sites p hsep g hr hbig)

#print axioms six_sites

end CyclePorts
