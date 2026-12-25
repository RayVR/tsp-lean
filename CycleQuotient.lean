import ShortCycleLoads
import ThreeTreeFlow

/-!
# Walks after contraction of short cycles

The quotient has the same walk test if the cycle edges have a budget of
one per row on average. The exterior budgets can vary with the edges.
-/

namespace RailBridge.Join

open Finset Subdivision

variable {V E J : Type} [Fintype E] [Fintype J]

private theorem total_degrees {U : Type} [DecidableEq U]
    (g : E → U × U) (a : J → E → ℕ) (u : U) :
    (∑ j, loadDegree g (a j) u) = loadDegree g (fun e => ∑ j, a j e) u := by
  unfold loadDegree
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib,sum_ite_irrel,sum_ite_irrel]
  simp

variable [Fintype V] [DecidableEq V] {W : V → Type}
    [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)]

omit [Fintype V] in
private theorem degree_sum (g : E → Sigma W × Sigma W) (a : E → ℕ) (v : V) :
    (∑ i : W v, loadDegree g a ⟨v,i⟩) =
      loadDegree (fun e => ((g e).1.1,(g e).2.1)) a v := by
  have h (p : Sigma W) (m : ℕ) :
      (∑ i : W v, if p = ⟨v,i⟩ then m else 0) = if p.1 = v then m else 0 := by
    obtain ⟨u,i⟩ := p
    by_cases hu : u = v
    · subst u
      simp
    simp [Sigma.mk.injEq,hu]
  unfold loadDegree
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib,h,h]

private theorem added_degrees {U : Type} [Fintype U] [DecidableEq U]
    (g : E → U × U) (P : Equiv.Perm U) (a : E → ℕ) (x : U → ℕ) (i : U) :
    loadDegree (Sum.elim g (fun u => (u,P u))) (Sum.elim a x) i =
      loadDegree g a i + (x i + x (P.symm i)) := by
  rw [loadDegree,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  congr 1
  rw [sum_add_distrib]
  simp [Equiv.apply_eq_iff_eq_symm_apply]

private theorem quotient_degrees (g : E → Sigma W × Sigma W)
    (C : ∀ v, Equiv.Perm (W v)) (a : E → ℕ) (x : Sigma W → ℕ)
    (ha : ∀ i, Even (loadDegree (Sum.elim g (fun u => (u,Equiv.sigmaCongrRight C u)))
      (Sum.elim a x) i)) (v : V) :
    Even (loadDegree (fun e => ((g e).1.1,(g e).2.1)) a v) := by
  have h (i : W v) := ha ⟨v,i⟩
  simp only [added_degrees] at h
  simp only [Equiv.sigmaCongrRight_symm,
    Equiv.sigmaCongrRight_apply] at h
  have he := even_iff_two_dvd.mpr (Finset.dvd_sum (s := univ) fun i _ => even_iff_two_dvd.mp (h i))
  rw [sum_add_distrib,sum_add_distrib,degree_sum,
    Equiv.sum_comp (C v).symm (fun i => x ⟨v,i⟩)] at he
  simp only [Nat.even_iff] at he ⊢
  omega


omit [Fintype V] in
private theorem fill_budgets [Nonempty J] [DecidableEq J] (q : E → V × V) (b : E → ℕ)
    (he : ∀ v, Even (loadDegree q b v)) (a : J → E → ℕ)
    (hb : ∀ e, ∑ j, a j e ≤ b e)
    (hd : ∀ j v, Even (loadDegree q (a j) v)) :
    ∃ w : J → E → ℕ, (∀ e, ∑ j, w j e = b e) ∧ (∀ j e, a j e ≤ w j e) ∧
      ∀ j v, Even (loadDegree q (w j) v) := by
  obtain ⟨r⟩ := ‹Nonempty J›
  let w j e := a j e + if j = r then b e - ∑ i, a i e else 0
  have hf e : ∑ j, w j e = b e := by
    simp only [w,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    exact Nat.add_sub_of_le (hb e)
  refine ⟨w,hf,fun j e => Nat.le_add_right _ _,fun j v => ?_⟩
  have ho (i) (hi : i ≠ r) : Even (loadDegree q (w i) v) := by
    simpa [w,hi] using hd i v
  by_cases hj : j = r
  · subst j
    have hs : Even (∑ i, loadDegree q (w i) v) := by
      rw [total_degrees,show (fun e => ∑ i, w i e) = b from funext hf]
      exact he v
    rw [← sum_erase_add _ _ (mem_univ r)] at hs
    have hr := even_iff_two_dvd.mpr (Finset.dvd_sum (s := univ.erase r)
      fun i hi => even_iff_two_dvd.mp (ho i (mem_erase.mp hi).1))
    simp only [Nat.even_iff] at hs hr ⊢
    omega
  exact ho j hj


/-- Contract disjoint cycles of length at most five. Give each cycle edge
one unit per walk on average. The exterior budgets have even degree at
each initial vertex. This test preserves the list length. -/
theorem short_cycle_quotient_iff (J : Type) [Fintype J] [Nonempty J] [DecidableEq J]
    [∀ v, Nonempty (W v)] (g : E → Sigma W × Sigma W)
    (C : ∀ v, Equiv.Perm (W v))
    (hc : ∀ v, ∀ f : W v → Bool, (∀ i, f i = f (C v i)) → ∀ i j, f i = f j)
    (hn : ∀ v, Fintype.card (W v) ≤ 5)
    (b : E → ℕ) (he : ∀ u, Even (loadDegree g b u)) :
    let Q := fun e => ((g e).1.1,(g e).2.1)
    let G := Sum.elim g (fun u => (u,Equiv.sigmaCongrRight C u))
    (∃ a : J → E → ℕ, (∀ e, ∑ j, a j e ≤ b e) ∧
      (∀ j v, Even (loadDegree Q (a j) v)) ∧
      ∀ j, Connected Q (univ.filter fun e => 0 < a j e)) ↔
    ∃ (a : J → E → ℕ) (x : J → Sigma W → ℕ),
      (∀ e, ∑ j, a j e ≤ b e) ∧ (∀ i, ∑ j, x j i ≤ Fintype.card J) ∧
      (∀ j i, Even (loadDegree G (Sum.elim (a j) (x j)) i)) ∧
      ∀ j, Connected G (univ.filter fun e => 0 < Sum.elim (a j) (x j) e) := by
  intro Q G
  let p (v) : W v := Classical.arbitrary _
  constructor
  · rintro ⟨a,hb,hd,ha⟩
    have hq (v) : Even (loadDegree Q b v) := by
      rw [← degree_sum g b]
      exact even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ => even_iff_two_dvd.mp (he ⟨v,i⟩))
    obtain ⟨w,hw,hw',hd'⟩ := fill_budgets Q b hq a hb hd
    let z (v) (j) (i : W v) : ZMod 2 := loadDegree g (w j) ⟨v,i⟩
    have hz v j : ∑ i, z v j i = 0 := by
      unfold z
      rw [← Nat.cast_sum,degree_sum,ZMod.natCast_zmod_eq_zero_iff_dvd,← even_iff_two_dvd]
      exact hd' j v
    have ht v i : ∑ j, z v j i = 0 := by
      unfold z
      rw [← Nat.cast_sum,total_degrees,show (fun e => ∑ j, w j e) = b from funext hw,
        ZMod.natCast_zmod_eq_zero_iff_dvd,← even_iff_two_dvd]
      exact he _
    choose y hy hpar hcy using fun v => short_cycle_loads (hc v) (hn v) (z v) (hz v) (ht v)
    let x (j : J) (i : Sigma W) := y i.1 j i.2
    refine ⟨w,x,fun e => (hw e).le,fun i => hy i.1 i.2,fun j i => ?_,fun j f hf => ?_⟩
    · obtain ⟨v,i⟩ := i
      rw [added_degrees,even_iff_two_dvd,← ZMod.natCast_zmod_eq_zero_iff_dvd]
      simp only [Nat.cast_add,Equiv.sigmaCongrRight_symm,Equiv.sigmaCongrRight_apply,x,hpar]
      exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
    · let F v := f ⟨v,p v⟩
      have hconst (u : Sigma W) : f u = F u.1 := by
        obtain ⟨v,i⟩ := u
        exact hcy v j (fun t => f ⟨v,t⟩)
          (fun t ht => hf (.inr ⟨v,t⟩) (mem_filter.mpr
            ⟨mem_univ _,(mem_filter.mp ht).2⟩)) i (p v)
      have hcq (e) (he : e ∈ univ.filter fun e => 0 < a j e) :
          F (Q e).1 = F (Q e).2 := by
        have hp := lt_of_lt_of_le (mem_filter.mp he).2 (hw' j e)
        exact (hconst (g e).1).symm.trans ((hf (.inl e)
          (mem_filter.mpr ⟨mem_univ _,hp⟩)).trans (hconst (g e).2))
      intro u v
      exact (hconst u).trans ((ha j F hcq u.1 v.1).trans (hconst v).symm)
  rintro ⟨a,x,hb,_,hd,ha⟩
  refine ⟨a,hb,fun j => quotient_degrees g C (a j) (x j) (hd j),fun j f hf u v => ?_⟩
  have hh e (he : e ∈ univ.filter fun e => 0 < Sum.elim (a j) (x j) e) :
      f (G e).1.1 = f (G e).2.1 := by
    cases e with
    | inl e => exact hf e (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
    | inr i => rfl
  exact ha j (fun i => f i.1) hh ⟨u,p u⟩ ⟨v,p v⟩

#print axioms short_cycle_quotient_iff


/-- Allow a total deficit of six on cuts of partition classes.
Three marked vertices can each pay two units in their own class. -/
theorem three_connections_of_charges (q : E → V × V) (a : V → ℕ) (ha : ∑ v, a v ≤ 6)
    (h : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      6 ≤ (univ.filter fun e => f (q e).1 ≠ f (q e).2).card +
        ∑ v ∈ univ.filter (fun v => f v), a v) :
    Paired.TripleDensity q ∅ := by
  intro l _
  by_cases hn : (univ.image l).card ≤ 1
  · omega
  have hp := partition_edges q l 6 a (fun j hj ho => by
    obtain ⟨u,_,hu⟩ := mem_image.mp hj
    obtain ⟨v,hv⟩ := ho
    simpa using h (fun i => decide (l i = j)) ⟨u,v,by simp [hu,hv]⟩) (lt_of_not_ge hn)
  omega

omit [Fintype V] in
private theorem flow_degree {q : E → V × V} {x : E → ZMod 2}
    (hx : Binary.Flow q x) (v : V) :
    Even (loadDegree q (fun e => if x e = 1 then 1 else 0) v) := by
  rw [even_iff_two_dvd,← ZMod.natCast_zmod_eq_zero_iff_dvd,loadDegree,Nat.cast_sum]
  refine Eq.trans ?_ (hx (fun u => if u = v then 1 else 0))
  apply sum_congr rfl
  intro e _
  have he : x e = 0 ∨ x e = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _
  rcases he with he | he <;> simp [Binary.diff,he,CharTwo.sub_eq_add]

private theorem two_connected_rows [Nonempty V] [DecidableEq E] (q : E → V × V)
    (hq : Connected q univ) (hd : Paired.TripleDensity q ∅)
    (he : ∀ v, Even (loadDegree q (fun _ => 1) v)) :
    ∃ a : Bool → E → ℕ, (∀ e, ∑ j, a j e ≤ 1) ∧
      (∀ j v, Even (loadDegree q (a j) v)) ∧
      ∀ j, Connected q (univ.filter fun e => 0 < a j e) := by
  obtain ⟨x,hx,hc⟩ := Paired.triple_density_flow hq hd
  let a (j : Bool) (e : E) : ℕ := if decide (x e = 1) = j then 1 else 0
  have ha (e) : ∑ j, a j e = 1 := by simp [a]
  have ht v : Even (loadDegree q (a true) v) := by
    simpa [a] using flow_degree hx v
  refine ⟨a,fun e => (ha e).le,?_,fun j => ?_⟩
  · rintro (_|_) v
    · have hs : Even (∑ j, loadDegree q (a j) v) := by
        rw [total_degrees,show (fun e => ∑ j, a j e) = (fun _ => 1) from funext ha]
        exact he v
      rw [Fintype.sum_bool,Nat.even_add] at hs
      exact hs.mp (ht v)
    exact ht v
  have ht (e) : 0 < a j e ↔ decide (x e = 1) = j := by
    unfold a
    split <;> simp [*]
  simpa only [ht,Paired.color,union_empty] using hc j

/-- If the quotient admits three disjoint spanning trees, two walks
suffice in addition to the fixed connected even subgraph g. -/
theorem three_with_short_cycles [Nonempty V] [DecidableEq E] [∀ v, Nonempty (W v)]
    (g : E → Sigma W × Sigma W)
    (C : ∀ v, Equiv.Perm (W v))
    (hc : ∀ v, ∀ f : W v → Bool, (∀ i, f i = f (C v i)) → ∀ i j, f i = f j)
    (hn : ∀ v, Fintype.card (W v) ≤ 5)
    (hg : Connected g univ) (he : ∀ u, Even (loadDegree g (fun _ => 1) u))
    (hd : Paired.TripleDensity (fun e => ((g e).1.1,(g e).2.1)) ∅) :
    let G := Sum.elim g (fun u => (u,Equiv.sigmaCongrRight C u))
    ∃ x : Option Bool → E ⊕ Sigma W → ℕ,
      x none = Sum.elim (fun _ => 1) (fun _ => 0) ∧
      (∀ e, ∑ j, x j e ≤ 2) ∧ (∀ j v, Even (loadDegree G (x j) v)) ∧
      ∀ j, Connected G (univ.filter fun e => 0 < x j e) := by
  intro G
  let Q := fun e => ((g e).1.1,(g e).2.1)
  have hq : Connected Q univ := by
    intro f hf u v
    exact hg (fun i => f i.1) hf ⟨u,Classical.arbitrary _⟩ ⟨v,Classical.arbitrary _⟩
  have hdeg (v) : Even (loadDegree Q (fun _ => 1) v) := by
    rw [← degree_sum g (fun _ => 1)]
    exact even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ => even_iff_two_dvd.mp (he ⟨v,i⟩))
  obtain ⟨a,y,ha,hy,hpar,hconn⟩ := (short_cycle_quotient_iff Bool g C hc hn
    (fun _ => 1) he).mp (two_connected_rows Q hq hd hdeg)
  let x : Option Bool → E ⊕ Sigma W → ℕ
    | none => Sum.elim (fun _ => 1) (fun _ => 0)
    | some j => Sum.elim (a j) (y j)
  refine ⟨x,rfl,fun e => ?_,?_,?_⟩
  · rw [Fintype.sum_option]
    cases e with
    | inl e =>
      simp only [x,Sum.elim_inl]
      exact Nat.add_le_add_left (ha e) 1
    | inr i => simpa only [x,Sum.elim_inr,zero_add,Fintype.card_bool] using hy i
  · rintro (_|j) v
    · simp only [x,G,added_degrees,add_zero]
      exact he v
    exact hpar j v
  · rintro (_|j)
    · intro f hf
      exact hg f fun e _ => hf (.inl e) (by simp [x])
    exact hconn j

#print axioms three_connections_of_charges
#print axioms three_with_short_cycles

end RailBridge.Join
