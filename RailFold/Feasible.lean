import RailFold.Cuts

/-!
# The new table is a subtour point

Only cuts that separate the tips can lose weight. For each such cut use one unit step.
If the new link stays on one side, apply the initial bound with the entire path on the other side.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open PathSubtour FractionalCuts
variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {w : E → ℝ} {a b : ℝ}

def initial (S : Site V E n) (w : E → ℝ) (a b : ℝ) :=
  edges S.back (pack w (fun _ => 1) (fun z : Bool => if z then a else b))

def straight (S : Site V E n) (w : E → ℝ) :=
  edges S.front (pack w (fun _ => 1) (fun _ => 1))

omit [DecidableEq V] [Fintype E] in
theorem Site.step_ne (S : Site V E n) (j : Fin n) : (S.step j).1 ≠ (S.step j).2 := by
  intro h
  have he : j.castSucc = j.succ := S.p.injective h
  have := congrArg Fin.val he
  simp at this

omit [Fintype E] in
theorem Site.front_ne (S : Site V E n) (hg : ∀ e, (S.g e).1 ≠ (S.g e).2) :
    ∀ e, (S.front e).1 ≠ (S.front e).2 := by
  rintro (e|i|_)
  · change (S.g e).1 ≠ if (S.g e).2 = S.a then S.b else (S.g e).2
    split
    · exact S.left e _
    · exact hg e
  · exact S.step_ne _
  · exact S.off _

omit [Fintype E] [DecidableEq V] in
theorem Site.back_ne (S : Site V E n) (hg : ∀ e, (S.g e).1 ≠ (S.g e).2) :
    ∀ e, (S.back e).1 ≠ (S.back e).2 := by
  rintro (e|i|t)
  · exact hg e
  · exact S.step_ne _
  · cases t <;> exact S.off _

private theorem same_cut (hu : a + b = 1) {f : V → Bool} (he : f S.a = f S.b) :
    cross S.front (pack w (fun _ => 1) (fun _ => 1)) f =
      cross S.back (pack w (fun _ => 1) (fun z : Bool => if z then a else b)) f := by
  rw [front_cut,back_cut,cross_same _ he,he,ite_add_ite,hu,add_zero]

variable [Fintype V]

private theorem straight_cut (H : SubtourFeasible (initial S w a b))
    (hn : ∀ e, 0 ≤ w e) (hu : a+b=1) (f : V → Bool) (hf : Nonconstant f) :
    2 ≤ cross S.front (pack w (fun _ => 1) (fun _ => 1)) f := by
  by_cases he : f S.a = f S.b
  · rw [same_cut hu he]
    exact cross_bound H f hf
  have hp : 1 ≤ cross S.step (fun _ => 1) f :=
    (crosses (fun _ => zero_le_one) he).choose_spec
  rw [front_cut]
  by_cases hl : f S.u = f S.a
  · let j : Fin n := ⟨0,S.pos⟩
    have hh := cross_bound H (S.paint j (f S.b) (f S.b) f)
      ⟨S.u,S.b,by rw [S.paint_off _ _ _ _ S.off,S.paint_b,hl]; exact he⟩
    rw [back_cut,cross_paint,step_paint,S.paint_off _ _ _ _ S.off,
      S.paint_a,S.paint_b,hl,if_pos he,if_pos he,hu,if_neg (not_not.mpr rfl)] at hh
    rw [if_neg (not_not.mpr hl)]
    linarith
  · rw [if_pos hl]
    linarith [cross_nonneg S.move hn f]

omit [Fintype V] [Fintype E] in
private theorem first_step (S : Site V E n) :
    cross S.step (fun _ => 1) (fun v => decide (v = S.a)) = 1 := by
  let i : Fin n := ⟨0,S.pos⟩
  unfold cross
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · have h : i.castSucc = 0 := rfl
    simp [Site.step,Site.a,h,S.p.injective.eq_iff]
  intro j _ hj
  have h1 : j.castSucc ≠ 0 := by
    intro he
    apply hj
    have hv := congrArg Fin.val he
    exact Fin.ext hv
  simp [Site.step,Site.a,S.p.injective.eq_iff,h1]

omit [Fintype V] [Fintype E] in
private theorem last_step (S : Site V E n) :
    cross S.step (fun _ => 1) (fun v => decide (v = S.b)) = 1 := by
  have hn := S.pos
  let i : Fin n := ⟨n-1,by omega⟩
  have ht (j : Fin n) : j.castSucc ≠ Fin.last n := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  unfold cross
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · have h : i.succ = Fin.last n := Fin.ext (by simp [i]; omega)
    simp [Site.step,Site.b,h,S.p.injective.eq_iff,ht i]
  intro j _ hj
  have h1 : j.succ ≠ Fin.last n := by
    intro he
    apply hj
    apply Fin.ext
    have := congrArg Fin.val he
    simp at this
    dsimp [i]
    omega
  simp [Site.step,Site.b,S.p.injective.eq_iff,h1,ht j]

theorem contact_totals (H : SubtourFeasible (initial S w a b)) (hu : a+b=1) :
    S.mass w S.b = a ∧ S.mass w S.a = b := by
  have ha := H.degree_two S.a
  have hb := H.degree_two S.b
  have hu1 : S.u ≠ S.a := S.off 0
  have hu2 : S.u ≠ S.b := S.off _
  have he := tip_cut S w 0
  have hf := tip_cut S w (Fin.last n)
  change cross S.g w (fun v => decide (v = S.a)) = S.mass w S.a at he
  change cross S.g w (fun v => decide (v = S.b)) = S.mass w S.b at hf
  simp only [degree,initial,edges_cut,back_cut,mem_singleton,he,hf,first_step,last_step] at ha hb
  simp [hu1,hu2,S.ne,Ne.symm S.ne] at ha hb
  constructor <;> linarith

omit [Fintype V] in
private theorem final_cut (S : Site V E n) (w : E → ℝ) :
    cross S.move w (fun v => decide (v = S.b)) = S.mass w S.a + S.mass w S.b := by
  unfold Site.mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have h : (S.g e).1 ≠ S.b := S.left e _
  by_cases he : (S.g e).2 = S.a
  · simp [Site.move,h,he,S.ne]
  · simp [Site.move,h,he]

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem pack_nonneg (n : ℕ) (hw : ∀ e, 0 ≤ w e) :
    ∀ e : E ⊕ Fin n ⊕ Unit, 0 ≤ pack w (fun _ => 1) (fun _ => 1) e := by
  rintro (e|i|z)
  · exact hw e
  · exact zero_le_one
  · exact zero_le_one

/-- Straightening at contact weight one gives a feasible point on the same cities. -/
theorem straight_feasible (H : SubtourFeasible (initial S w a b))
    (hg : ∀ e, (S.g e).1 ≠ (S.g e).2) (hn : ∀ e, 0 ≤ w e) (hu : a+b=1) :
    SubtourFeasible (straight S w) where
  symm := edges_symm _ _
  diag_zero := edges_diag (S.front_ne hg) _
  nonneg := edges_nonneg _ (pack_nonneg n hn)
  degree_two := by
    intro v
    have hu1 : S.u ≠ S.a := S.off 0
    have hu2 : S.u ≠ S.b := S.off _
    obtain ⟨ha,hb⟩ := contact_totals H hu
    simp only [degree,straight,edges_cut,mem_singleton]
    by_cases h1 : S.a = v
    · subst v
      rw [front_cut,first_cut,first_step]
      norm_num [hu1]
    by_cases h2 : S.b = v
    · subst v
      rw [front_cut,final_cut,last_step,ha,hb]
      simp [hu2,S.ne]
      linarith
    have ht := H.degree_two v
    simp only [degree,initial,edges_cut,mem_singleton] at ht
    rw [same_cut hu (by simp [h1,h2])]
    exact ht
  subtour := by
    intro U hn' hp
    rw [straight,edges_cut]
    exact straight_cut H hn hu _ (cut_nonconstant hn' hp)

#print axioms straight_feasible

end
end RailFold
