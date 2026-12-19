import SquareInterfaces

/-!
# Laminar row cuts

Two series cuts with the permitted relation cannot cross.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem Rows.quadrant {a : I → Bool} {f g : V → Bool}
    (hf : Rows v x a f) (hg : Rows v x a g) (q : Bool × Bool) :
    Rows v x a (quadrant f g q) := by
  constructor
  · intro u w huw
    unfold SquareAxes.quadrant
    rw [hf.1 u w huw,hg.1 u w huw]
  intro i p t hpt
  unfold view SquareAxes.quadrant
  rw [show f (v (i,p)) = f (v (i,t)) from hf.2 i p t hpt,
    show g (v (i,p)) = g (v (i,t)) from hg.2 i p t hpt]

omit [Fintype V] [DecidableEq V] in
private theorem quadrant_nonconstant {f g : V → Bool}
    (q : Bool × Bool) (z : Bool × Bool → V)
    (hz : ∀ p, f (z p) = p.1 ∧ g (z p) = p.2) :
    PathSubtour.Nonconstant (quadrant f g q) := by
  let t : Bool × Bool := (!q.1,q.2)
  refine ⟨z q,z t,?_⟩
  unfold quadrant
  have hq := hz q
  have ht := hz t
  simp [hq.1,hq.2,ht.1,ht.2,t]

private theorem two_of_sum_eight (c : Bool × Bool → ℕ)
    (hl : ∀ q, 2 ≤ c q) (hs : ∑ q, c q = 8) : ∀ q, c q = 2 := by
  intro q
  have h00 := hl (false,false)
  have h01 := hl (false,true)
  have h10 := hl (true,false)
  have h11 := hl (true,true)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at hs
  cases q with
  | mk q₁ q₂ => cases q₁ <;> cases q₂ <;> omega

private theorem bool_select (a b t : Bool) (hab : a ≠ b) :
    decide (a = t) ≠ decide (b = t) := by
  cases a <;> cases b <;> cases t <;> simp_all

theorem Frame.row_laminar (h : Frame v x) {a : I → Bool} {r i s j : I}
    {f g : V → Bool} (hr : r ≠ i) (hs : s ≠ j)
    (hri : Series v x a r i) (hsj : Series v x a s j)
    (hd : r = s ∨ ¬ Partner v x r s) (hf : Rows v x a f) (hg : Rows v x a g)
    (hb : boundary v f = {r,i}) (hc : boundary v g = {s,j})
    (u : V) (hu : f u = false) (hu' : g u = false)
    (w : V) (hw : f w = true) (hw' : g w = true) :
    (∀ z, f z = true → g z = true) ∨ (∀ z, g z = true → f z = true) := by
  by_contra hn
  rw [not_or] at hn
  push_neg at hn
  obtain ⟨z10,hz10f,hz10g⟩ := hn.1
  obtain ⟨z01,hz01g,hz01f⟩ := hn.2
  have hz10g' : g z10 = false := by cases hgz : g z10 <;> simp_all
  have hz01f' : f z01 = false := by cases hfz : f z01 <;> simp_all
  let z : Bool × Bool → V := fun q =>
    if q = (false,false) then u else if q = (true,true) then w else
      if q = (true,false) then z10 else z01
  have hz : ∀ q, f (z q) = q.1 ∧ g (z q) = q.2 := by
    rintro ⟨q₁,q₂⟩
    cases q₁ <;> cases q₂ <;> simp [z,hu,hu',hw,hw',hz10f,hz10g',hz01f',hz01g]
  have hmin (q : Bool × Bool) : 2 ≤ (boundary v (quadrant f g q)).card :=
    h.min_row_cut (hf.quadrant hg q) (quadrant_nonconstant q z hz)
  have hsum := boundary_quadrant_sum v f g
  have huCard : (boundary v f ∪ boundary v g).card ≤ 4 := by
    rw [hb,hc]
    calc
      ({r,i} ∪ {s,j} : Finset I).card ≤ ({r,i} : Finset I).card + ({s,j} : Finset I).card :=
        card_union_le _ _
      _ ≤ 4 := Nat.add_le_add card_le_two card_le_two
  have hsumLower : 8 ≤ ∑ q : Bool × Bool, (boundary v (quadrant f g q)).card := by
    have h00 := hmin (false,false)
    have h01 := hmin (false,true)
    have h10 := hmin (true,false)
    have h11 := hmin (true,true)
    simp only [Fintype.sum_prod_type,Fintype.sum_bool]
    omega
  have huEq : (boundary v f ∪ boundary v g).card = 4 := by omega
  have hsumEq : ∑ q : Bool × Bool, (boundary v (quadrant f g q)).card = 8 := by omega
  have htwo (q : Bool × Bool) : (boundary v (quadrant f g q)).card = 2 :=
    two_of_sum_eight _ hmin hsumEq q
  have hpairs : Disjoint ({r,i} : Finset I) ({s,j} : Finset I) := by
    apply card_union_eq_card_add_card.mp
    rw [card_pair hr,card_pair hs]
    simpa [hb,hc] using huEq
  have hrs : r ≠ s := by
    intro hrs
    subst s
    exact Finset.disjoint_left.mp hpairs (mem_insert_self _ _) (mem_insert_self _ _)
  have hr_not_g : r ∉ boundary v g := by
    rw [hc]
    intro hrg
    exact Finset.disjoint_left.mp hpairs (mem_insert_self _ _) hrg
  have hs_not_f : s ∉ boundary v f := by
    rw [hb]
    intro hsf
    exact Finset.disjoint_left.mp hpairs hsf (mem_insert_self _ _)
  have hrf : view v f r (false,false) ≠ view v f r (true,true) := by
    have : r ∈ boundary v f := by rw [hb]; simp
    simpa [boundary] using this
  have hrg : view v g r (false,false) = view v g r (true,true) := by
    simpa [boundary] using hr_not_g
  have hsf : view v f s (false,false) = view v f s (true,true) := by
    simpa [boundary] using hs_not_f
  have hsg : view v g s (false,false) ≠ view v g s (true,true) := by
    have : s ∈ boundary v g := by rw [hc]; simp
    simpa [boundary] using this
  let q : Bool × Bool := (view v f s (false,false),view v g r (false,false))
  have hqr : r ∈ boundary v (quadrant f g q) := by
    simp only [boundary,mem_filter,mem_univ,true_and]
    change decide (_ ∧ _) ≠ decide (_ ∧ _)
    have hrf' : f (v (r,false,false)) ≠ f (v (r,true,true)) := by simpa [view] using hrf
    have hrg' : g (v (r,false,false)) = g (v (r,true,true)) := by simpa [view] using hrg
    simp only [q,view,Prod.fst,Prod.snd]
    simpa [hrg'] using bool_select _ _ _ hrf'
  have hqs : s ∈ boundary v (quadrant f g q) := by
    simp only [boundary,mem_filter,mem_univ,true_and]
    change decide (_ ∧ _) ≠ decide (_ ∧ _)
    have hsf' : f (v (s,false,false)) = f (v (s,true,true)) := by simpa [view] using hsf
    have hsg' : g (v (s,false,false)) ≠ g (v (s,true,true)) := by simpa [view] using hsg
    simp only [q,view,Prod.fst,Prod.snd]
    simpa [hsf'] using bool_select _ _ _ hsg'
  have hqeq : boundary v (quadrant f g q) = {r,s} := by
    symm
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hqr
      · exact hqs
    · rw [htwo q,card_pair hrs]
  have hseries : Series v x a r s :=
    ⟨hrs,quadrant f g q,hf.quadrant hg q,hqeq⟩
  have hp : Partner v x r s := ⟨a r,a s,h.series_iff.mp hseries⟩
  rcases hd with hrs' | hnp
  · exact hrs hrs'
  · exact hnp hp

#print axioms Frame.row_laminar

end
end SquareAxes
