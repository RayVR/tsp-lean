import RailFold.Feasible

/-!
# The support along a path of unit entries

The path steps use the full internal weight. The two tips are the only possible contacts.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open FractionalCuts
variable {V : Type} {n : ℕ} [DecidableEq V]
    {p : Fin (n+1) ↪ V} {u : V} {x : V → V → ℝ}

def pathPart (p : Fin (n+1) ↪ V) (v w : V) :=
  ∑ j : Fin n, edgeInd (p j.castSucc) (p j.succ) v w

def cities (p : Fin (n+1) ↪ V) := univ.image p

theorem mem_cities (p : Fin (n+1) ↪ V) (i : Fin (n+1)) : p i ∈ cities p :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem eq_cities {v : V} : v ∈ cities p ↔ ∃ i, v = p i := by
  simp [cities,eq_comm]

theorem path_zero {v : V} (h : v ∉ cities p) (w : V) : pathPart p v w = 0 := by
  have hv : ∀ j, v ≠ p j := not_exists.mp (mt eq_cities.mpr h)
  simp [pathPart,edgeInd,hv]

theorem path_step (p : Fin (n+1) ↪ V) (j : Fin n) :
    pathPart p (p j.castSucc) (p j.succ) = 1 := by
  unfold pathPart
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · have he : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
    simp [edgeInd,p.injective.eq_iff,he]
  intro i _ hi
  have hl : j.castSucc ≠ i.castSucc := fun he => hi (Fin.ext (congrArg Fin.val he.symm : i.castSucc.val = j.castSucc.val))
  have hr : ¬(j.castSucc = i.succ ∧ j.succ = i.castSucc) := by
    simp only [Fin.ext_iff,Fin.coe_castSucc,Fin.val_succ]
    omega
  simp [edgeInd,p.injective.eq_iff,hl,hr]

theorem path_symm (p : Fin (n+1) ↪ V) (v w : V) : pathPart p v w = pathPart p w v :=
  sum_congr rfl fun _ _ => edgeInd_symm _ _ _ _

variable [Fintype V] (hx : SubtourFeasible x)
    (hs : ∀ j : Fin n, x (p j.castSucc) (p j.succ) = 1)
include hx hs

theorem path_le (v w : V) : pathPart p v w ≤ x v w := by
  by_cases h1 : ∃ i : Fin n, v = p i.castSucc ∧ w = p i.succ
  · obtain ⟨i,rfl,rfl⟩ := h1
    rw [path_step,hs]
  by_cases h2 : ∃ i : Fin n, w = p i.castSucc ∧ v = p i.succ
  · obtain ⟨i,rfl,rfl⟩ := h2
    rw [path_symm,path_step,hx.symm,hs]
  refine le_trans (le_of_eq ?_) (hx.nonneg v w)
  refine sum_eq_zero (fun j _ => ?_)
  have ha := not_exists.mp h1 j
  have hb : ¬(v = p j.succ ∧ w = p j.castSucc) := mt And.symm (not_exists.mp h2 j)
  simp [edgeInd,ha,hb]

/-- The subtour inequality excludes all chords between the cities of the unit path. -/
theorem inside_path (hu : u ∉ cities p) {v w : V} (hv : v ∈ cities p) (hw : w ∈ cities p) :
    x v w = pathPart p v w := by
  have hcut := hx.subtour (cities p) ⟨v,hv⟩ (fun he => hu (he.symm ▸ mem_univ _))
  rw [cutWeight_eq_two_mul_card_sub hx.row_sum] at hcut
  have hcard : (cities p).card = n + 1 := by
    simp [cities,card_image_of_injective _ p.injective]
  rw [hcard] at hcut
  push_cast at hcut
  have hsum : crossWeight (pathPart p) (cities p) (cities p) = (n:ℝ) * 2 := by
    unfold crossWeight pathPart
    simp_rw [sum_comm (s := cities p) (t := univ)]
    simp only [edgeInd,sum_add_distrib,sum_ite_pair,mem_cities,and_self,if_true]
    simp
    ring
  have hh (i j : V) : 0 ≤ x i j - pathPart p i j := sub_nonneg.mpr (path_le hx hs i j)
  have hr : ∑ i ∈ cities p, ∑ j ∈ cities p, (x i j - pathPart p i j) = 0 := by
    apply le_antisymm _ (sum_nonneg fun i _ => sum_nonneg fun j _ => hh i j)
    simp only [sum_sub_distrib]
    unfold crossWeight at hsum hcut
    linarith
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => hh v j)).mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hh i j)).mp hr v hv) w hw)

/-- A city strictly between the tips uses its two units on its neighbors. -/
theorem internal_zero (j : Fin (n+1)) (h0 : j ≠ 0) (hn : j ≠ Fin.last n)
    {v : V} (hv : v ∉ cities p) : x v (p j) = 0 := by
  let l := j.pred h0
  let r := j.castPred hn
  have hl : l.succ = j := Fin.succ_pred _ _
  have hr : r.castSucc = j := Fin.castSucc_castPred _ _
  have hd : p l.castSucc ≠ p r.succ := p.injective.ne (by
    intro he
    have h1 := congrArg Fin.val he
    have h2 := congrArg Fin.val hl
    have h3 := congrArg Fin.val hr
    simp only [Fin.val_succ,Fin.coe_castSucc] at h1 h2 h3
    omega)
  have hv1 : v ≠ p l.castSucc := fun he => hv (he.symm ▸ mem_cities p _)
  have hv2 : v ≠ p r.succ := fun he => hv (he.symm ▸ mem_cities p _)
  have h := sum_le_univ_sum_of_nonneg (s := {v,p l.castSucc,p r.succ})
    (f := x (p j)) (fun a => hx.nonneg _ a)
  have hl' : x (p j) (p l.castSucc) = 1 := by rw [hx.symm,← hl,hs]
  have hr' : x (p j) (p r.succ) = 1 := by rw [← hr,hs]
  simp [hv1,hv2,hd,hl',hr',hx.row_sum] at h
  rw [hx.symm]
  linarith [hx.nonneg (p j) v]

end
end RailFold

/-!
## All exterior edges of a subtour point

Give each exterior pair one index. Direct each contact to the path tip.
The columns at the two tips keep different indices after the change.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open FractionalCuts
variable {V : Type} {n : ℕ} [DecidableEq V]
    {p : Fin (n+1) ↪ V} {u : V} {x : V → V → ℝ}
variable [Fintype V]

def contacts (p : Fin (n+1) ↪ V) (u : V) : Finset (V × V) :=
  univ.filter fun e => e.1 ∉ cities p ∧
    ((e.2 ∉ cities p ∧ Fintype.equivFin V e.1 < Fintype.equivFin V e.2) ∨
      (e.1 ≠ u ∧ (e.2 = p 0 ∨ e.2 = p (Fin.last n))))

def frame (hn : 0 < n) (hu : u ∉ cities p) : Site V ↥(contacts p u) n where
  pos := hn
  p := p
  u := u
  g := fun e => e.val
  off := fun i he => hu (he.symm ▸ mem_cities p i)
  left := fun e i he => (mem_filter.mp e.property).2.1 (he.symm ▸ mem_cities p i)
  right := by
    intro e i he
    rcases (mem_filter.mp e.property).2.2 with h|h
    · exact (h.1 (he.symm ▸ mem_cities p i)).elim
    rcases h.2 with h1|h2
    · exact Or.inl (p.injective (he.symm.trans h1))
    · exact Or.inr (p.injective (he.symm.trans h2))

def atPair (x : V → V → ℝ) {T : Finset (V × V)} (e : ↥T) := x e.val.1 e.val.2

theorem frame_ne (hn : 0 < n) (hu : u ∉ cities p) :
    ∀ e, ((frame hn hu).g e).1 ≠ ((frame hn hu).g e).2 := by
  intro e he
  change e.val.1 = e.val.2 at he
  obtain ⟨hl,h⟩ := (mem_filter.mp e.property).2
  rcases h with ⟨_,h⟩ | ⟨_,h|h⟩
  · rw [he] at h
    exact lt_irrefl _ h
  · exact hl ((he.trans h).symm ▸ mem_cities p 0)
  · exact hl ((he.trans h).symm ▸ mem_cities p _)

omit [Fintype V] in
private theorem coe_edges (T : Finset (V × V)) (x : V → V → ℝ) (v w : V) :
    edges (fun e : ↥T => e.val) (atPair x) v w =
      (if (v,w) ∈ T then x v w else 0) + (if (w,v) ∈ T then x w v else 0) := by
  unfold edges atPair
  rw [sum_coe_sort T (fun e => x e.1 e.2 * edgeInd e.1 e.2 v w)]
  have he (e : V × V) : x e.1 e.2 * edgeInd e.1 e.2 v w =
      (if (v,w) = e then x e.1 e.2 else 0) + (if (w,v) = e then x e.1 e.2 else 0) := by
    rcases e with ⟨s,t⟩
    simp [edgeInd,Prod.mk.injEq,mul_add,mul_ite,and_comm]
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]

private theorem original_formula (hn : 0 < n) (hu : u ∉ cities p) (v w : V) :
    initial (frame hn hu) (atPair x) (x u (p 0)) (x u (p (Fin.last n))) v w =
      ((if (v,w) ∈ contacts p u then x v w else 0) +
        (if (w,v) ∈ contacts p u then x w v else 0)) +
      (pathPart p v w +
      (x u (p 0) * edgeInd u (p 0) v w +
        x u (p (Fin.last n)) * edgeInd u (p (Fin.last n)) v w)) := by
  rw [← coe_edges]
  simp only [initial,edges,Site.back,pack,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,one_mul]
  rfl

variable (hx : SubtourFeasible x) (hn : 0 < n) (hu : u ∉ cities p)
    (hs : ∀ j : Fin n, x (p j.castSucc) (p j.succ) = 1)
include hx hn hu hs

private theorem off_original (v w : V) (hv : v ∉ cities p) :
    initial (frame hn hu) (atPair x) (x u (p 0)) (x u (p (Fin.last n))) v w = x v w := by
  rw [original_formula,path_zero hv]
  have ht (i : Fin (n+1)) : v ≠ p i := fun he => hv (he.symm ▸ mem_cities p i)
  have hoff (i : Fin (n+1)) : u ≠ p i := (frame hn hu).off i
  have hd : p 0 ≠ p (Fin.last n) := (frame hn hu).ne
  by_cases hw : w ∈ cities p
  · obtain ⟨j,rfl⟩ := eq_cities.mp hw
    by_cases hj : j = 0
    · subst j
      by_cases h : v = u <;> simp [contacts,hv,mem_cities,h,hoff,edgeInd,ht,hd]
    by_cases hj' : j = Fin.last n
    · subst j
      by_cases h : v = u <;> simp [contacts,hv,mem_cities,h,hoff,edgeInd,ht,Ne.symm hd]
    · simp [contacts,mem_cities,edgeInd,ht,p.injective.eq_iff,hj,hj',internal_zero hx hs j hj hj' hv]
  · have hw' (i : Fin (n+1)) : w ≠ p i := fun he => hw (he.symm ▸ mem_cities p i)
    rcases lt_trichotomy (Fintype.equivFin V v) (Fintype.equivFin V w) with h|h|h
    · simp [contacts,hv,hw,ht,hw',h,not_lt_of_ge h.le,edgeInd]
    · have h' := (Fintype.equivFin V).injective h
      subst w
      simp [contacts,hv,ht,edgeInd,hx.diag_zero]
    · simp [contacts,hv,hw,ht,hw',h,not_lt_of_ge h.le,edgeInd,hx.symm w v]

theorem initial_eq :
    initial (frame hn hu) (atPair x) (x u (p 0)) (x u (p (Fin.last n))) = x := by
  funext v w
  by_cases hv : v ∈ cities p
  · by_cases hw : w ∈ cities p
    · have hvu : v ≠ u := by rintro rfl; contradiction
      have hwu : w ≠ u := by rintro rfl; contradiction
      rw [original_formula,inside_path hx hs hu hv hw]
      simp [contacts,hv,hw,edgeInd,hvu,hwu]
    · rw [initial,edges_symm,hx.symm v w]
      exact off_original hx hn hu hs w v hw
  · exact off_original hx hn hu hs v w hv

#print axioms initial_eq

end
end RailFold

/-!
## The change on the city table

The new city keeps all its contacts off the path.
The last tip receives the sum of the initial contacts.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open PathSubtour FractionalCuts
variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {w : E → ℝ} {a b : ℝ}

omit [Fintype E] in
private theorem no_incident {s t v z : V} (hv : v ≠ s) (hz : z ≠ s) :
    edgeInd s t v z = 0 := by simp [edgeInd,hv,hz]

theorem initial_entry (S : Site V E n) (w : E → ℝ) (a b : ℝ) (v z : V) :
    initial S w a b v z = edges S.g w v z +
      (pathPart S.p v z + (a * edgeInd S.u S.a v z + b * edgeInd S.u S.b v z)) := by
  simp only [initial,edges,Site.back,pack,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,one_mul]
  rfl

theorem straight_entry (S : Site V E n) (w : E → ℝ) (v z : V) :
    straight S w v z = edges S.move w v z + (pathPart S.p v z + edgeInd S.u S.a v z) := by
  simp only [straight,edges,Site.front,pack,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_unique,one_mul]
  rfl

theorem straight_steps (S : Site V E n) (w : E → ℝ) (j : Fin n) :
    straight S w (S.p j.castSucc) (S.p j.succ) = 1 := by
  have h : edges S.move w (S.p j.castSucc) (S.p j.succ) = 0 := by
    refine sum_eq_zero fun e _ => ?_
    simp only [Site.move]
    rw [no_incident (Ne.symm (S.left e j.castSucc)) (Ne.symm (S.left e j.succ)),mul_zero]
  rw [straight_entry,h,path_step,no_incident (Ne.symm (S.off _)) (Ne.symm (S.off _)),
    zero_add,add_zero]

theorem straight_link (S : Site V E n) (w : E → ℝ) : straight S w S.u S.a = 1 := by
  have h : edges S.move w S.u S.a = 0 := by
    refine sum_eq_zero fun e _ => ?_
    have hv : S.a ≠ (S.g e).1 := Ne.symm (S.left e _)
    by_cases he : (S.g e).2 = S.a
    · simp [Site.move,edgeInd,he,hv,S.ne]
    · simp [Site.move,edgeInd,he,hv,Ne.symm he]
  have ho : S.u ∉ cities S.p := mt eq_cities.mp (not_exists.mpr S.off)
  have hu : S.u ≠ S.a := S.off _
  rw [straight_entry,h,path_zero ho]
  simp [edgeInd,hu]

theorem straight_off (S : Site V E n) (w : E → ℝ) (a b : ℝ) {v z : V}
    (hva : v ≠ S.a) (hvb : v ≠ S.b) (hza : z ≠ S.a) (hzb : z ≠ S.b) :
    straight S w v z = initial S w a b v z := by
  have h : edges S.move w v z = edges S.g w v z := by
    refine sum_congr rfl fun e _ => ?_
    by_cases he : (S.g e).2 = S.a <;> simp [Site.move,edgeInd,he,hva,hvb,hza,hzb]
  rw [straight_entry,initial_entry,h]
  simp [edgeInd,hva,hvb,hza,hzb]

theorem last_total (S : Site V E n) (w : E → ℝ) (a b : ℝ) {v : V}
    (hv : v ∉ cities S.p) (hu : v ≠ S.u) :
    straight S w v S.b = initial S w a b v S.a + initial S w a b v S.b := by
  have h : edges S.move w v S.b = edges S.g w v S.a + edges S.g w v S.b := by
    unfold edges
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    have ha : S.a ≠ (S.g e).1 := Ne.symm (S.left e _)
    have hb : S.b ≠ (S.g e).1 := Ne.symm (S.left e _)
    by_cases he : (S.g e).2 = S.a
    · simp [Site.move,edgeInd,he,ha,hb,Ne.symm S.ne]
    · simp [Site.move,edgeInd,he,ha,hb,Ne.symm he]
  rw [straight_entry,initial_entry,initial_entry,h,path_zero hv,path_zero hv]
  have ha : v ≠ S.a := (not_exists.mp (mt eq_cities.mpr hv)) _
  have hb : v ≠ S.b := (not_exists.mp (mt eq_cities.mpr hv)) _
  simp [edgeInd,hu,ha,hb]

end
end RailFold
