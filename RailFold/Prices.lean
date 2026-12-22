import RailFold.Feasible

/-!
# Price of a contact after the change

The link has the cheaper of the two prices. Each exterior contact pays the excess at the opposite tip.
These prices preserve the fractional cost. They cover the cost of each repaired row.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {h : E → ℕ} {d : Fin n → ℕ} {m : ℕ}

/-- A parity route between distinct cities has at least one edge between distinct cities. -/
theorem route_lower (g : E → V × V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (δ : ℝ)
    (hl : ∀ e, (g e).1 ≠ (g e).2 → δ ≤ w e) {P : E → ZMod 2} {u v : V} (huv : u ≠ v)
    (hp : ∀ f : V → ZMod 2, ∑ e, P e * (f (g e).1 + f (g e).2) = f u + f v) :
    δ ≤ ∑ e, (P e).val * w e := by
  let f (t : V) : ZMod 2 := if t = u then 1 else 0
  have hn : ∃ e, P e * (f (g e).1 + f (g e).2) ≠ 0 := by
    by_contra h
    push_neg at h
    have hc := hp f
    simp only [h,sum_const_zero] at hc
    simp [f,huv.symm] at hc
  obtain ⟨e,he⟩ := hn
  have he' : (g e).1 ≠ (g e).2 := by
    intro hh
    have hz : ∀ t : ZMod 2, t + t = 0 := by decide
    exact he (by rw [hh,hz,mul_zero])
  have hval : (P e).val = 1 := by
    have hh := ZMod.val_pos.mpr (show P e ≠ 0 from fun eq => he (by rw [eq,zero_mul]))
    have hb := ZMod.val_lt (P e)
    omega
  refine le_trans ?_ (single_le_sum (f := fun i => (P i).val * w i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i)) (mem_univ e))
  simpa only [hval,Nat.cast_one,one_mul] using hl e he'

def cheap (S : Site V E n) (c : V → V → ℝ) := min (c S.u S.a) (c S.u S.b)

def price (S : Site V E n) (c : V → V → ℝ) (e : E) : ℝ :=
  c (S.g e).1 (S.g e).2 +
    (if (S.g e).2 = S.a then c S.u S.b - cheap S c else 0) +
    (if (S.g e).2 = S.b then c S.u S.a - cheap S c else 0)

def charges (S : Site V E n) (c : V → V → ℝ) :=
  pack (price S c) (fun i => c (S.step i).1 (S.step i).2) (fun _ : Unit => cheap S c)

omit [Fintype E] in
theorem charges_nonneg (c : V → V → ℝ) (hn : ∀ v w, 0 ≤ c v w) :
    ∀ e, 0 ≤ charges S c e := by
  rintro (e|i|z)
  · change 0 ≤ price S c e
    unfold price cheap
    exact add_nonneg (add_nonneg (hn _ _)
      (ite_nonneg (sub_nonneg.mpr (min_le_right _ _)) le_rfl))
      (ite_nonneg (sub_nonneg.mpr (min_le_left _ _)) le_rfl)
  · exact hn _ _
  · exact le_min (hn _ _) (hn _ _)

omit [Fintype E] in
theorem charges_lower (c : V → V → ℝ) (δ : ℝ)
    (hδ : ∀ u v, u ≠ v → δ ≤ c u v)
    (hg : ∀ e, (S.g e).1 ≠ (S.g e).2) :
    ∀ e, δ ≤ charges S c e := by
  rintro (e | i | z)
  · change δ ≤ price S c e
    have hbase : δ ≤ c (S.g e).1 (S.g e).2 := hδ _ _ (hg e)
    have hleft : 0 ≤ if (S.g e).2 = S.a then c S.u S.b - cheap S c else 0 :=
      ite_nonneg (sub_nonneg.mpr (min_le_right _ _)) le_rfl
    have hright : 0 ≤ if (S.g e).2 = S.b then c S.u S.a - cheap S c else 0 :=
      ite_nonneg (sub_nonneg.mpr (min_le_left _ _)) le_rfl
    unfold price
    linarith
  · exact hδ _ _ (S.step_ne i)
  · change δ ≤ cheap S c
    exact le_min (hδ _ _ (S.off 0)) (hδ _ _ (S.off (Fin.last n)))

theorem price_sum (c : V → V → ℝ) (w : E → ℝ) :
    ∑ e, w e * price S c e =
      (∑ e, w e * c (S.g e).1 (S.g e).2) +
        S.mass w S.a * (c S.u S.b - cheap S c) +
        S.mass w S.b * (c S.u S.a - cheap S c) := by
  simp only [price,Site.mass,mul_add,sum_add_distrib,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]

theorem price_total {w : E → ℝ} {a b : ℝ}
    (ha : S.mass w S.b = a) (hb : S.mass w S.a = b) (hu : a+b=1) (c : V → V → ℝ) :
    (∑ e, pack w (fun _ => 1) (fun _ => 1) e * charges S c e) =
    ∑ e, pack w (fun _ => 1) (fun t : Bool => if t then a else b) e *
      c (S.back e).1 (S.back e).2 := by
  simp only [charges,Site.back,pack,Fintype.sum_sum_type,Fintype.sum_bool,
    Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,if_true,Bool.false_eq_true,if_false,one_mul]
  rw [price_sum,ha,hb]
  linear_combination - cheap S c * hu

private theorem premium {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (s t f m A B : ℕ) (hs : s ≤ B) (ht : t ≤ A) (hu : s+t+f ≤ m) :
    ∃ p q : ℕ, p+q=f ∧
    ((s+p:ℕ):ℝ) * x + ((t+q:ℕ):ℝ) * y ≤
      m * min x y + A * (y - min x y) + B * (x - min x y) := by
  have h1 : ((s+t+f:ℕ) : ℝ) * min x y ≤ m * min x y :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (le_min hx hy)
  have h2 : (t:ℝ) * (y - min x y) ≤ A * (y - min x y) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (sub_nonneg.mpr (min_le_right x y))
  have h3 : (s:ℝ) * (x - min x y) ≤ B * (x - min x y) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (sub_nonneg.mpr (min_le_left x y))
  rcases le_total x y with h|h
  · refine ⟨f,0,rfl,?_⟩
    rw [min_eq_left h] at *
    push_cast at *
    linarith
  · refine ⟨0,f,zero_add _,?_⟩
    rw [min_eq_right h] at *
    push_cast at *
    linarith

theorem price_repair (c : V → V → ℝ) (hn : ∀ v w, 0 ≤ c v w)
    {r : E ⊕ Fin n ⊕ Unit → ℕ} (H : Row S.front r) :
    ∃ z, Row S.back z ∧
      (∑ e, (z e : ℝ) * c (S.back e).1 (S.back e).2) ≤
        ∑ e, (r e : ℝ) * charges S c e := by
  let h := fun e => r (.inl e)
  let d := fun i => r (.inr (.inl i))
  let m := r (.inr (.inr ()))
  have hr : r = pack h d (fun _ => m) := by
    funext e
    rcases e with e|i|⟨⟩ <;> rfl
  have H' : Row S.front (pack h d (fun _ => m)) := hr ▸ H
  obtain ⟨s,t,f,hs,ht,hm,hc⟩ := repair H'
  obtain ⟨p,q,hq,hprice⟩ := premium (hn S.u S.a) (hn S.u S.b) s t f m _ _ hs ht hm
  obtain ⟨d',hd',hz⟩ := hc p q hq
  have hh (v : V) : S.mass (fun e => (h e : ℝ)) v = ((S.mass h v : ℕ) : ℝ) := by
    simp [Site.mass]
  have hcost : ∑ j, (d' j : ℝ) * c (S.step j).1 (S.step j).2 ≤
      ∑ j, (d j : ℝ) * c (S.step j).1 (S.step j).2 :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd' j)) (hn _ _)
  refine ⟨_,hz,?_⟩
  rw [hr]
  simp only [charges,Site.back,pack,Fintype.sum_sum_type,Fintype.sum_bool,
    Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,if_true,Bool.false_eq_true,if_false]
  rw [price_sum c (fun e => (h e : ℝ)),hh,hh]
  unfold cheap
  linarith only [hcost,hprice]

omit [DecidableEq V] in
theorem Row.of_parity {g : E → V × V} (w : E → ℝ) {P F : Finset E} [DecidableEq E]
    (hp : EvenState g P) (hc : Connected g (P ∪ F)) :
    ∃ h, Row g h ∧ ∑ e, (h e : ℝ) * w e = (∑ e ∈ P, w e) + 2 * ∑ e ∈ F, w e := by
  let h := fun e => (if e ∈ P then 1 else 0 : ℕ) + (if e ∈ F then 2 else 0)
  refine ⟨h,⟨fun f => ?_,fun f hf => ?_⟩,?_⟩
  · have h2 : (2 : ZMod 2) = 0 := by decide
    simpa [h,h2,ite_mul,← sum_filter] using hp f
  · refine hc f fun e he => hf e ?_
    rcases mem_union.mp he with he|he
    · simp [h,he]
    · simp [h,he]
  · simp [h,add_mul,ite_mul,sum_add_distrib,← sum_filter,mul_sum]

end
end RailFold

/-!
## The same prices work for the subtour LP

A fractional solution can have a degree above two after expansion along shortest paths.
The cut bounds suffice. Give the minimum feasible amount to the more expensive link.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open PathSubtour FractionalCuts
variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {h : E → ℝ} {d : Fin n → ℝ} {m : ℝ}

private theorem share {x y s t A B : ℝ}
    (hs : s ≤ B) (ht : t ≤ A) (hm : s+t ≤ m) :
    ∃ p q : ℝ, s ≤ p ∧ t ≤ q ∧ p+q=m ∧
      p * x + q * y ≤ m * min x y + A * (y - min x y) + B * (x - min x y) := by
  rcases le_total x y with h|h
  · refine ⟨m-t,t,by linarith,le_rfl,by ring,?_⟩
    rw [min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)]
  · refine ⟨s,m-s,le_rfl,by linarith,by ring,?_⟩
    rw [min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)]

variable [Fintype V] [Nontrivial V] {c x : V → V → ℝ}
    (ho : IsLPOptimum c x) (hs : ∀ u v, c u v = c v u)
    (ht : ∀ u v z, c u z ≤ c u v + c v z)
    (hg : ∀ e, (S.g e).1 ≠ (S.g e).2)
include ho hs ht hg

private theorem split_lower
    (hn : ∀ e, 0 ≤ h e) (hd : ∀ i, 0 ≤ d i) (hm : 0 ≤ m)
    (H : ∀ f, Nonconstant f → 2 ≤ cross S.front (pack h d (fun _ => m)) f) :
    objective c x ≤ ∑ e, pack h d (fun _ => m) e * charges S c e := by
  obtain ⟨s,t,h1,h2,h3,h4,h5,h6⟩ := link_bounds hn hd hm H
  obtain ⟨p,q,hp,hq,hpq,hprice⟩ := share (x := c S.u S.a) (y := c S.u S.b) h3 h4 h5
  have hnn : ∀ e, 0 ≤ pack h d (fun z : Bool => if z then p else q) e := by
    rintro (e|i|z)
    · exact hn e
    · exact hd i
    · cases z
      · exact h2.trans hq
      · exact h1.trans hp
  have hh := lower_cost ho hs ht (S.back_ne hg) hnn (h6 p q hp hq hpq)
  refine hh.trans ?_
  simp only [charges,Site.back,pack,Fintype.sum_sum_type,Fintype.sum_bool,
    Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,if_true,Bool.false_eq_true,if_false]
  rw [price_sum c h]
  unfold cheap
  linarith only [hprice]

theorem front_lower {y : E ⊕ Fin n ⊕ Unit → ℝ}
    (hn : ∀ e, 0 ≤ y e)
    (H : ∀ f, Nonconstant f → 2 ≤ cross S.front y f) :
    objective c x ≤ ∑ e, y e * charges S c e := by
  let h := fun e => y (.inl e)
  let d := fun i => y (.inr (.inl i))
  let m := y (.inr (.inr ()))
  have he : y = pack h d (fun _ => m) := by
    funext e
    rcases e with e|i|⟨⟩ <;> rfl
  rw [he] at H ⊢
  exact split_lower ho hs ht hg (fun e => hn (.inl e))
    (fun i => hn (.inr (.inl i))) (hn (.inr (.inr ()))) H

#print axioms front_lower

end
end RailFold

/-!
## Fractional use of shortest paths

A binary path across a cut has an edge on that cut.
Thus the paths of a subtour point preserve all cut lower bounds in the edge graph.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open PathSubtour FractionalCuts CutObjectives
variable {V E : Type} [Fintype E] {g : E → V × V} {c : V → V → ℝ} {w : E → ℝ}

private theorem route_cut {P : E → ZMod 2} {u v : V}
    (hp : ∀ f : V → ZMod 2,
      (∑ e, P e * (f (g e).1 + f (g e).2)) = f u + f v) (f : V → Bool) :
    (if f u ≠ f v then (1 : ℝ) else 0) ≤
      ∑ e, (P e).val * (if f (g e).1 ≠ f (g e).2 then (1 : ℝ) else 0) := by
  have hn (e : E) : 0 ≤ ((P e).val : ℝ) *
      (if f (g e).1 ≠ f (g e).2 then (1 : ℝ) else 0) :=
    mul_nonneg (Nat.cast_nonneg _) (ite_nonneg zero_le_one le_rfl)
  split
  next h =>
    have hex : ∃ e, P e ≠ 0 ∧ f (g e).1 ≠ f (g e).2 := by
      by_contra! hh
      let z := fun a => if f a then (1 : ZMod 2) else 0
      have hz : z u + z v = 0 := by
        rw [← hp]
        apply sum_eq_zero
        intro e _
        by_cases h0 : P e = 0
        · rw [h0,zero_mul]
        · dsimp only [z]
          rw [hh e h0,zmod_two_double,mul_zero]
      unfold z at hz
      cases hu : f u <;> cases hv : f v <;> simp_all
    obtain ⟨e,he,hd⟩ := hex
    refine le_trans ?_ (single_le_sum (fun i _ => hn i) (mem_univ e))
    rw [if_pos hd,mul_one]
    exact_mod_cast (show 1 ≤ (P e).val from ZMod.val_pos.mpr he)
  exact sum_nonneg fun i _ => hn i

variable [Fintype V] [DecidableEq V]

theorem expand_routes
    (hroute : ∀ u v, ∃ P : E → ZMod 2,
      (∀ f : V → ZMod 2,
        (∑ e, P e * (f (g e).1 + f (g e).2)) = f u + f v) ∧
      (∑ e, (P e).val * w e) = c u v)
    {x : V → V → ℝ} (hx : SubtourFeasible x) :
    ∃ k : E → ℝ, (∀ e, 0 ≤ k e) ∧
      (∀ f, Nonconstant f → 2 ≤ cross g k f) ∧
      ∑ e, k e * w e = objective c x := by
  choose P hp hw using hroute
  let k := fun e => (1/2:ℝ) * ∑ u, ∑ v, x u v * (P u v e).val
  have calc_cost (r : E → ℝ) :
      ∑ e, k e * r e = (1/2:ℝ) * ∑ u, ∑ v, x u v * ∑ e, (P u v e).val * r e := by
    simp only [k,mul_assoc,← mul_sum,sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl (fun u _ => ?_)
    rw [sum_comm]
    simp only [mul_sum,mul_assoc]
  refine ⟨k,fun e => ?_,fun f hf => ?_,?_⟩
  · exact mul_nonneg (by norm_num) (sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (hx.nonneg u v) (Nat.cast_nonneg _))
  · obtain ⟨U,hn,he,hU⟩ := cut_side hf
    have hb := hx.subtour U hn he
    rw [← objective_delta hx.symm,objective_comm,objective] at hb
    let r := fun e => if f (g e).1 ≠ f (g e).2 then (1 : ℝ) else 0
    have hc : cross g k f = ∑ e, k e * r e := by simp [cross,r,mul_ite]
    rw [hc,calc_cost]
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left ?_ (hx.nonneg a b)
    simpa only [delta,← congrFun hU a,← congrFun hU b] using route_cut (hp a b) f
  · rw [calc_cost,objective_comm]
    simp only [hw,objective]

#print axioms expand_routes

end
end RailFold

/-!
## Metric comparison on the same city set

The new metric has no cheaper tour. The fractional point costs no more.
At an LP optimum the change preserves optimality and the objective value.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open PathSubtour FractionalCuts
variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {w : E → ℝ} {a b : ℝ}
open TSPRealTours
variable [Fintype V] [Nontrivial V] {c : V → V → ℝ}

/-- The shortest distances for the new link and the contact prices serve the two sides of the LP. -/
theorem metric_transfer (H : SubtourFeasible (initial S w a b))
    (hg : ∀ e, (S.g e).1 ≠ (S.g e).2) (hn : ∀ e, 0 ≤ w e) (hu : a+b=1)
    (r : V) (hs : ∀ u v, c u v = c v u) (hd : ∀ u, c u u = 0)
    (hc : ∀ u v, 0 ≤ c u v) (ht : ∀ u v z, c u z ≤ c u v + c v z)
    (δ : ℝ) (hδ : ∀ u v, u ≠ v → δ ≤ c u v) :
    ∃ D : V → V → ℝ, (∀ u v, D u v = D v u) ∧ (∀ u, D u u = 0) ∧
      (∀ u v, 0 ≤ D u v) ∧ (∀ u v z, D u z ≤ D u v + D v z) ∧
      (∀ u v, u ≠ v → δ ≤ D u v) ∧
      objective D (straight S w) ≤ objective c (initial S w a b) ∧
      (∀ l, IsTour r l → ∃ l', IsTour r l' ∧ pathCost c r l' r ≤ pathCost D r l r) ∧
      (IsLPOptimum c (initial S w a b) →
        IsLPOptimum D (straight S w) ∧ objective D (straight S w) = objective c (initial S w a b)) := by
  classical
  have hy := straight_feasible H hg hn hu
  have hw := charges_nonneg (S := S) c hc
  obtain ⟨D,ds,dd,dn,dt,hedge,hroute⟩ :=
    parity_metric S.front (full_connected hy) (charges S c) hw
  have hwδ : ∀ e, δ ≤ charges S c e := charges_lower c δ hδ hg
  have dδ : ∀ u v, u ≠ v → δ ≤ D u v := by
    intro u v huv
    obtain ⟨P, hP, hcostP⟩ := hroute u v
    rw [← hcostP]
    exact route_lower S.front hw δ (fun e _ => hwδ e) huv hP
  obtain ⟨ha,hb⟩ := contact_totals H hu
  have hcost : objective D (straight S w) ≤ objective c (initial S w a b) := by
    rw [straight,edges_cost _ _ ds,initial,edges_cost _ _ hs,← price_total ha hb hu c]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hedge e) (pack_nonneg n hn e)
  refine ⟨D,ds,dd,dn,dt,dδ,hcost,fun l hl => ?_,fun hopt => ?_⟩
  · obtain ⟨P,F,hP,hF,hmax⟩ := compress_routes S.front r (charges S c) hw hroute l hl
    obtain ⟨k,hk,heq⟩ := Row.of_parity (charges S c) (g := S.front) (P := P) (F := F) hP hF
    obtain ⟨z,hz,hprice⟩ := price_repair c hc hk
    obtain ⟨l',hl',hc'⟩ := counted_tour S.back z hz.even hz.conn r
    exact ⟨l',hl',(hc' c hs hd ht).trans ((hprice.trans_eq heq).trans hmax)⟩
  · have hlow (z : V → V → ℝ) (hz : SubtourFeasible z) :
        objective c (initial S w a b) ≤ objective D z := by
      obtain ⟨k,hk,hcut,hp⟩ := expand_routes hroute hz
      exact (front_lower hopt hs ht hg hk hcut).trans_eq hp
    exact ⟨⟨hy,fun z hz => hcost.trans (hlow z hz)⟩,le_antisymm hcost (hlow _ hy)⟩

#print axioms metric_transfer

end
end RailFold
