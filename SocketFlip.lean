import SocketMask

/-!
# Isolated cap vertices

A balanced square split or a nonconstant triangle has an isolated vertex.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type}

def flipAt [DecidableEq V] (f : V → Bool) (u : V) (w : V) : Bool :=
  if w = u then !f w else f w

theorem flipAt_self [DecidableEq V] (f : V → Bool) (u : V) :
    flipAt f u u = !f u := by simp [flipAt]

theorem flipAt_ne [DecidableEq V] (f : V → Bool) {u w : V} (h : w ≠ u) :
    flipAt f u w = f w := by simp [flipAt,h]

private def flipChange [DecidableEq V] (f : V → Bool) (u a b : V) : ℝ :=
  (if a = u then if b = u then 0 else 1 - 2 * fee f a b else 0) +
    if b = u then if a = u then 0 else 1 - 2 * fee f a b else 0

private theorem fee_flipAt [DecidableEq V] (f : V → Bool) (u a b : V) :
    fee (flipAt f u) a b = fee f a b + flipChange f u a b := by
  by_cases ha : a = u
  · subst a
    by_cases hb : b = u
    · subst b
      simp [flipAt,flipChange,fee]
    · cases h₀ : f u <;> cases h₁ : f b <;>
        norm_num [flipAt,flipChange,fee,hb,h₀,h₁]
  · by_cases hb : b = u
    · subst b
      cases h₀ : f a <;> cases h₁ : f u <;>
        norm_num [flipAt,flipChange,fee,ha,h₀,h₁]
    · simp [flipAt,flipChange,fee,ha,hb]

theorem price_flipAt [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    (hx : SubtourFeasible x) (f : V → Bool) (u : V)
    (hu : ∑ w, fee f u w * x u w = 1) :
    price x (flipAt f u) = price x f := by
  have hc : objective (flipChange f u) x = 0 := by
    unfold objective flipChange
    simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_irrel,
      sum_const_zero,add_zero]
    apply mul_eq_zero.mpr
    right
    rw [Fintype.sum_ite_eq' u]
    have hd : x u u = 0 := hx.diag_zero u
    have hrow := hx.row_sum u
    have hfirst : (∑ b, if b = u then 0 else (1 - 2 * fee f u b) * x u b) = 0 := by
      rw [show (∑ b, if b = u then 0 else (1 - 2 * fee f u b) * x u b) =
          ∑ b, (1 - 2 * fee f u b) * x u b by
        apply sum_congr rfl
        intro b _
        by_cases hb : b = u
        · subst b
          simp [hd]
        · simp [hb]]
      simp only [sub_mul,one_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      linarith
    rw [hfirst,zero_add]
    rw [show (∑ a, ∑ b, if b = u then
        (if a = u then 0 else (1 - 2 * fee f a b) * x a b) else 0) =
        ∑ a, if a = u then 0 else (1 - 2 * fee f a u) * x a u by
      apply sum_congr rfl
      intro a _
      rw [Fintype.sum_ite_eq' u]]
    have hsecond : (∑ a, if a = u then 0 else (1 - 2 * fee f a u) * x a u) = 0 := by
      rw [show (∑ a, if a = u then 0 else (1 - 2 * fee f a u) * x a u) =
          ∑ a, (1 - 2 * fee f u a) * x u a by
        apply sum_congr rfl
        intro a _
        by_cases ha : a = u
        · subst a
          simp [hd]
        · simp [ha,fee_symm f a u,hx.symm a u]]
      simp only [sub_mul,one_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      linarith
    rw [hsecond]
  change objective (fee (flipAt f u)) x = objective (fee f) x
  rw [show fee (flipAt f u) = fun a b => fee f a b + flipChange f u a b by
    funext a b
    exact fee_flipAt f u a b]
  rw [CutObjectives.objective_add,hc,add_zero]

theorem isolated_square {c : Bool × Bool → Bool} (hz : shift c = 0)
    (hs : share c = 1) :
    ∃ p, (∀ q, q ≠ p → c q = !c p) ∧ share c = 1 := by
  have he : crosses c false = crosses c true := by
    unfold shift at hz
    have hr : (crosses c false : ℝ) = crosses c true := by linarith
    exact_mod_cast hr
  let u := fun p : Bool × Bool =>
    if p.1 then if p.2 then c (true,true) else c (true,false)
    else if p.2 then c (false,true) else c (false,false)
  have hcu : c = u := by
    funext p
    rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  have htotal : (univ.filter fun p : Bool × Bool => c p ≠ c (next p)).card = 2 := by
    unfold share fee at hs
    rw [sum_boole (fun p : Bool × Bool => c p ≠ c (next p)) univ] at hs
    have hc : ((univ.filter fun p : Bool × Bool => c p ≠ c (next p)).card : ℝ) = 2 := by
      linarith
    exact_mod_cast hc
  rw [hcu] at he htotal ⊢
  have hh : ∀ a b d e : Bool,
      let z := fun p : Bool × Bool =>
        if p.1 then if p.2 then a else b else if p.2 then d else e
      crosses z false = crosses z true →
      (univ.filter fun p : Bool × Bool => z p ≠ z (next p)).card = 2 →
      ∃ p, ∀ q, q ≠ p → z q = !z p := by
    intro a b d e
    cases a <;> cases b <;> cases d <;> cases e <;> decide
  obtain ⟨p,hp⟩ := hh _ _ _ _ he htotal
  exact ⟨p,hp,hs⟩

theorem isolated_triangle {c : Fin 3 → Bool} (hc : ∃ p q, c p ≠ c q) :
    ∃ p, ∀ q, q ≠ p → c q = !c p := by
  have hh : ∀ a b d : Bool,
      let z : Fin 3 → Bool := ![a,b,d]
      (∃ p q, z p ≠ z q) → ∃ p, ∀ q, q ≠ p → z q = !z p := by decide
  have he : c = ![c 0,c 1,c 2] := by
    funext p
    fin_cases p <;> rfl
  rw [he] at hc ⊢
  exact hh _ _ _ hc

theorem flip_square_constant [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) (f : V → Bool) (i : I) (p : Bool × Bool)
    (hp : ∀ q, q ≠ p → view v f i q = !view v f i p) :
    ∀ q r, view v (flipAt f (v (i,p))) i q =
      view v (flipAt f (v (i,p))) i r := by
  intro q r
  have he (s : Bool × Bool) : v (i,s) = v (i,p) ↔ s = p := by
    constructor
    · intro hs
      exact congrArg Prod.snd (h.injective hs)
    · exact congrArg (fun z => v (i,z))
  by_cases hq : q = p <;> by_cases hr : r = p
  · subst q
    subst r
    rfl
  · subst q
    rw [view,view,flipAt_self,flipAt_ne _ ((not_congr (he r)).mpr hr)]
    exact (hp r hr).symm
  · subst r
    rw [view,view,flipAt_ne _ ((not_congr (he q)).mpr hq),flipAt_self]
    exact hp q hq
  · rw [view,view,flipAt_ne _ ((not_congr (he q)).mpr hq),
      flipAt_ne _ ((not_congr (he r)).mpr hr)]
    change view v f i q = view v f i r
    rw [hp q hq,hp r hr]

theorem flip_triangle_constant [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) (f : V → Bool) (i : T) (p : Fin 3)
    (hp : ∀ q, q ≠ p → f (t (i,q)) = !f (t (i,p))) :
    ∀ q r, flipAt f (t (i,p)) (t (i,q)) = flipAt f (t (i,p)) (t (i,r)) := by
  intro q r
  have he (s : Fin 3) : t (i,s) = t (i,p) ↔ s = p := by
    constructor
    · intro hs
      exact congrArg Prod.snd (h.unique hs)
    · exact congrArg (fun z => t (i,z))
  by_cases hq : q = p <;> by_cases hr : r = p
  · subst q
    subst r
    rfl
  · subst q
    rw [flipAt_self,flipAt_ne _ ((not_congr (he r)).mpr hr)]
    exact (hp r hr).symm
  · subst r
    rw [flipAt_ne _ ((not_congr (he q)).mpr hq),flipAt_self]
    exact hp q hq
  · rw [flipAt_ne _ ((not_congr (he q)).mpr hq),
      flipAt_ne _ ((not_congr (he r)).mpr hr),hp q hq,hp r hr]

#print axioms isolated_square
#print axioms isolated_triangle
#print axioms flip_square_constant
#print axioms flip_triangle_constant
#print axioms price_flipAt

end
end SquareAxes
