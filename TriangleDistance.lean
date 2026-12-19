import DirectedMetric
import TriangleWalkBound
import SubtourGroups

/-!
# The normalized metric on a triangle expansion

Rail steps have length one. Cap edges have length two.
The given subtour point is optimal for the shortest-path metric.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

private abbrev TriangleBase (I : Type) (n : ℕ) := (I × Fin n) ⊕ (I × Bool)

private abbrev TriangleArc (I : Type) (n : ℕ) := TriangleBase I n × Bool

private def triangleEnds (R : Equiv.Perm (I × Bool)) :
    TriangleArc I n → City I n × City I n
  | (.inl (i, s), false) => ((i, s.castSucc), (i, s.succ))
  | (.inl (i, s), true) => ((i, s.succ), (i, s.castSucc))
  | (.inr p, false) => (tip n p, tip n (R p))
  | (.inr p, true) => (tip n (R p), tip n p)

private def triangleWeight : TriangleArc I n → ℕ
  | (.inl _, _) => 1
  | (.inr _, _) => 2

private def triangleTable (R : Equiv.Perm (I × Bool))
    (z : TriangleArc I n → ℕ) (u v : City I n) : ℕ :=
  ∑ e, if triangleEnds R e = (u, v) ∨ triangleEnds R e = (v, u) then z e else 0

private theorem triangleTable_symm (R : Equiv.Perm (I × Bool))
    (z : TriangleArc I n → ℕ) (u v : City I n) :
    triangleTable R z u v = triangleTable R z v u := by
  unfold triangleTable
  apply sum_congr rfl
  intro e _
  by_cases h : triangleEnds R e = (u, v) ∨ triangleEnds R e = (v, u)
  · rw [if_pos h, if_pos (h.elim Or.inr Or.inl)]
  · rw [if_neg h, if_neg]
    exact fun k => h (k.elim Or.inr Or.inl)

omit [Fintype I] [DecidableEq I] in
@[simp] private theorem triangleWeight_pos (e : TriangleArc I n) :
    1 ≤ triangleWeight e := by
  rcases e with ⟨e, b⟩
  cases e <;> simp [triangleWeight]

omit [DecidableEq I] in
private theorem triangle_flux_zero (R : Equiv.Perm (I × Bool))
    (g : City I n → Bool) :
    DirectedGap.flux (triangleEnds R) (fun _ => 1) g = 0 := by
  unfold DirectedGap.flux
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro e _
  rw [Fintype.sum_bool]
  rcases e with e | p <;> simp [triangleEnds]

omit [DecidableEq I] in
private theorem triangle_variation (R : Equiv.Perm (I × Bool))
    (g : City I n → Bool) :
    DirectedGap.variation (triangleEnds R) (fun _ => 1) g =
      2 * (univ.filter fun e : TriangleBase I n =>
        g (triangleEnds R (e, false)).1 ≠
          g (triangleEnds R (e, false)).2).card := by
  unfold DirectedGap.variation
  rw [Fintype.sum_prod_type, card_filter, mul_sum]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  rcases e with e | p
  · cases h₁ : g (e.1, e.2.castSucc) <;>
      cases h₂ : g (e.1, e.2.succ) <;> simp [triangleEnds, h₁, h₂]
  · cases h₁ : g (tip n p) <;> cases h₂ : g (tip n (R p)) <;>
      simp [triangleEnds, h₁, h₂]

omit [DecidableEq I] in
private theorem color_constant_of_base (R : Equiv.Perm (I × Bool))
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (g : City I n → Bool)
    (hz : ∀ e : TriangleBase I n,
      g (triangleEnds R (e, false)).1 = g (triangleEnds R (e, false)).2) :
    ∀ u v, g u = g v := by
  have hrail (i : I) (t : Fin (n + 1)) : g (i, t) = g (i, 0) := by
    induction t using Fin.induction with
    | zero => rfl
    | succ s ih =>
      exact (hz (.inl (i, s))).symm.trans ih
  let q : I → Bool := fun i => g (i, 0)
  have hcap (p : I × Bool) : q p.1 = q (R p).1 := by
    exact (hrail p.1 (tip n p).2).symm.trans
      ((hz (.inr p)).trans (hrail (R p).1 (tip n (R p)).2))
  have hq : ∀ i j, q i = q j := by
    by_contra hn
    push_neg at hn
    obtain ⟨i, j, hij⟩ := hn
    have hnc : PathSubtour.Nonconstant q := ⟨i, j, hij⟩
    have hb := h4 q hnc
    have he : (univ.filter fun p : I × Bool => q p.1 ≠ q (R p).1) = ∅ := by
      exact filter_eq_empty_iff.mpr fun p _ hp => hp (hcap p)
    rw [he, card_empty] at hb
    omega
  intro u v
  exact (hrail u.1 u.2).trans ((hq u.1 v.1).trans (hrail v.1 v.2).symm)

omit [DecidableEq I] in
private theorem triangle_spanning (R : Equiv.Perm (I × Bool))
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card) :
    DirectedGap.Spanning (triangleEnds (n := n) R) (fun _ => 1) := by
  constructor
  · exact triangle_flux_zero R
  intro g hg
  rw [triangle_variation]
  have hne : (univ.filter fun e : TriangleBase I n =>
      g (triangleEnds R (e, false)).1 ≠
        g (triangleEnds R (e, false)).2).Nonempty := by
    by_contra hempty
    have hz : ∀ e : TriangleBase I n,
        g (triangleEnds R (e, false)).1 = g (triangleEnds R (e, false)).2 := by
      intro e
      by_contra he
      exact hempty ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    obtain ⟨u, v, huv⟩ := hg
    exact huv (color_constant_of_base R h4 g hz u v)
  have hc : 1 ≤ (univ.filter fun e : TriangleBase I n =>
      g (triangleEnds R (e, false)).1 ≠
        g (triangleEnds R (e, false)).2).card := card_pos.mpr hne
  omega

omit [Fintype I] [DecidableEq I] in
private theorem triangleBase_unique (hn : 0 < n)
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (hsep : ∀ p, R (R p) ≠ p) {e q : TriangleBase I n}
    (h : triangleEnds R (e, false) = triangleEnds R (q, false) ∨
      triangleEnds R (e, false) =
        ((triangleEnds R (q, false)).2, (triangleEnds R (q, false)).1)) :
    e = q := by
  let s : I → Fin n := fun _ => ⟨0, hn⟩
  have htip : Function.Injective (tip n : I × Bool → City I n) :=
    Function.LeftInverse.injective (endOf_tip s)
  rcases e with e | p <;> rcases q with q | t
  · rcases e with ⟨i, s⟩
    rcases q with ⟨j, u⟩
    simp only [triangleEnds, Prod.mk.injEq] at h
    rcases h with h | h
    · exact congrArg Sum.inl (Prod.ext h.1.1
        (Fin.ext (congrArg (fun z : Fin (n + 1) => z.val) h.1.2)))
    · exfalso
      have h₁ := congrArg Fin.val h.1.2
      have h₂ := congrArg Fin.val h.2.2
      simp at h₁ h₂
      omega
  · simp only [triangleEnds, Prod.mk.injEq, tip] at h
    rcases h with h | h
    · exact (hR t (h.1.1.symm.trans h.2.1)).elim
    · exact (hR t (h.2.1.symm.trans h.1.1)).elim
  · simp only [triangleEnds, Prod.mk.injEq, tip] at h
    rcases h with h | h
    · exact (hR p (h.2.1.trans h.1.1.symm).symm).elim
    · exact (hR p (h.2.1.trans h.1.1.symm).symm).elim
  · simp only [triangleEnds] at h
    rcases h with h | h
    · exact congrArg Sum.inr (htip (congrArg Prod.fst h))
    · have hpt : p = R t := htip (congrArg Prod.fst h)
      have hrp : R p = t := htip (congrArg Prod.snd h)
      subst p
      exact (hsep t hrp).elim

private theorem triangleTable_base (hn : 0 < n)
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (hsep : ∀ p, R (R p) ≠ p) (z : TriangleArc I n → ℕ)
    (e : TriangleBase I n) :
    triangleTable R z (triangleEnds R (e, false)).1
      (triangleEnds R (e, false)).2 = z (e, false) + z (e, true) := by
  unfold triangleTable
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single e]
  · rw [Fintype.sum_bool]
    have hr : triangleEnds R (e, true) =
        ((triangleEnds R (e, false)).2, (triangleEnds R (e, false)).1) := by
      rcases e with e | p <;> rfl
    simp [hr, Nat.add_comm]
  · intro q hqe
    have hnone (b : Bool) : ¬ (triangleEnds R (q, b) = triangleEnds R (e, false) ∨
        triangleEnds R (q, b) =
          ((triangleEnds R (e, false)).2, (triangleEnds R (e, false)).1)) := by
      intro h
      have hu : triangleEnds R (q, false) = triangleEnds R (e, false) ∨
          triangleEnds R (q, false) =
            ((triangleEnds R (e, false)).2, (triangleEnds R (e, false)).1) := by
        cases b
        · exact h
        · have hr : triangleEnds R (q, true) =
              ((triangleEnds R (q, false)).2, (triangleEnds R (q, false)).1) := by
              rcases q with q | p <;> rfl
          rw [hr] at h
          rcases h with h | h
          · exact Or.inr (congrArg (fun z : City I n × City I n => (z.2, z.1)) h)
          · exact Or.inl (congrArg (fun z : City I n × City I n => (z.2, z.1)) h)
      exact hqe (triangleBase_unique hn R hR hsep hu)
    rw [Fintype.sum_bool]
    simp [hnone false, hnone true]

private theorem triangleTable_cut (R : Equiv.Perm (I × Bool))
    (z : TriangleArc I n → ℕ) (g : City I n → Bool) :
    railCut (triangleTable R z) g =
      DirectedGap.variation (triangleEnds R) z g := by
  unfold railCut triangleTable DirectedGap.variation
  conv_lhs =>
    enter [2, u]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : g (triangleEnds R e).1 = true ∧
      g (triangleEnds R e).2 = false
  · have hnot : ¬ (g (triangleEnds R e).2 = true ∧
        g (triangleEnds R e).1 = false) := by simp [h.1, h.2]
    rw [sum_eq_single (triangleEnds R e).1]
    · rw [sum_eq_single (triangleEnds R e).2]
      · simp [h.1, h.2]
      · intro v hv hve
        simp only [mem_filter, mem_univ, true_and] at hv
        simp only [ite_eq_right_iff]
        intro hor
        rcases hor with hor | hor
        · exact (hve (congrArg (fun z : City I n × City I n => z.2) hor).symm).elim
        · have hev : (triangleEnds R e).1 = v :=
            congrArg (fun z : City I n × City I n => z.1) hor
          exact Bool.noConfusion (h.1.symm.trans (congrArg g hev) |>.trans hv)
      · simp [h.2]
    · intro u hu hue
      simp only [mem_filter, mem_univ, true_and] at hu
      apply sum_eq_zero
      intro v hv
      simp only [ite_eq_right_iff]
      intro hor
      rcases hor with hor | hor
      · exact (hue (congrArg (fun z : City I n × City I n => z.1) hor).symm).elim
      · have hvf : g v = false := (mem_filter.mp hv).2
        have heu : (triangleEnds R e).2 = u :=
          congrArg (fun z : City I n × City I n => z.2) hor
        exact Bool.noConfusion (hu.symm.trans (congrArg g heu.symm) |>.trans h.2)
    · simp [h.1]
  · by_cases k : g (triangleEnds R e).2 = true ∧
        g (triangleEnds R e).1 = false
    · rw [sum_eq_single (triangleEnds R e).2]
      · rw [sum_eq_single (triangleEnds R e).1]
        · simp [k.1, k.2]
        · intro v hv hve
          simp only [mem_filter, mem_univ, true_and] at hv
          simp only [ite_eq_right_iff]
          intro hor
          rcases hor with hor | hor
          · have hev : (triangleEnds R e).2 = v :=
              congrArg (fun z : City I n × City I n => z.2) hor
            exact Bool.noConfusion (k.1.symm.trans (congrArg g hev) |>.trans hv)
          · exact (hve (congrArg (fun z : City I n × City I n => z.1) hor).symm).elim
        · simp [k.2]
      · intro u hu hue
        simp only [mem_filter, mem_univ, true_and] at hu
        apply sum_eq_zero
        intro v hv
        simp only [ite_eq_right_iff]
        intro hor
        rcases hor with hor | hor
        · have heu : (triangleEnds R e).1 = u :=
            congrArg (fun z : City I n × City I n => z.1) hor
          exact Bool.noConfusion (hu.symm.trans (congrArg g heu.symm) |>.trans k.2)
        · exact (hue (congrArg (fun z : City I n × City I n => z.2) hor).symm).elim
      · simp [k.1]
    · have heq : g (triangleEnds R e).1 = g (triangleEnds R e).2 := by
        cases h₁ : g (triangleEnds R e).1 <;>
          cases h₂ : g (triangleEnds R e).2 <;> simp_all
      rw [if_neg (by simpa using heq)]
      apply sum_eq_zero
      intro u hu
      apply sum_eq_zero
      intro v hv
      simp only [ite_eq_right_iff]
      intro hor
      have hut : g u = true := (mem_filter.mp hu).2
      have hvf : g v = false := (mem_filter.mp hv).2
      rcases hor with hor | hor
      · have := congrArg (fun w => (g w.1, g w.2)) hor
        simp [hut, hvf, heq] at this
      · have := congrArg (fun w => (g w.1, g w.2)) hor
        simp [hut, hvf, heq] at this

private theorem railStep_one {R : Equiv.Perm (I × Bool)} {r : City I n}
    {x : City I n → City I n → ℝ} (hx : SubtourFeasible x)
    (hv : Value r R x) (hR : ∀ p, p.1 ≠ (R p).1) (i : I) (s : Fin n) :
    x (i, s.castSucc) (i, s.succ) = 1 := by
  let u : City I n := (i, s.castSucc)
  let v : City I n := (i, s.succ)
  have he : u ≠ v := by
    intro h
    have := congrArg (fun z : City I n => z.2.val) h
    simp [u, v] at this
  have hvalue := hv (edgeInd u v) (edgeInd_symm u v)
  rw [CutObjectives.objective_edge_value hx.symm] at hvalue
  have hline (j : I) : line (edgeInd u v) (rails n j) = if j = i then 1 else 0 := by
    rw [rails, line_ofFn]
    by_cases hji : j = i
    · subst j
      rw [sum_eq_single s]
      · simp [u, v, edgeInd, he]
      · intro t _ hts
        have h₁ : ¬(t.castSucc = s.castSucc ∧ t.succ = s.succ) := by
          intro h
          exact hts (Fin.ext (congrArg (fun z : Fin (n + 1) => z.val) h.1))
        have h₂ : ¬(t.castSucc = s.succ ∧ t.succ = s.castSucc) := by
          intro h
          have h₁ := congrArg Fin.val h.1
          have h₂ := congrArg Fin.val h.2
          simp at h₁ h₂
          omega
        simp [edgeInd, u, v, h₁, h₂, hts]
      · simp
    · rw [if_neg hji]
      apply sum_eq_zero
      intro t _
      simp [edgeInd, u, v, hji]
  have hcap (p : I × Bool) : edgeInd u v (tip n p) (tip n (R p)) = 0 := by
    by_cases hp : p.1 = i
    · subst i
      simp [edgeInd, u, v, tip, (hR p).symm]
    · simp [edgeInd, u, v, tip, hp]
  simp only [portSum, portCity_rails] at hvalue
  simp_rw [hline, hcap] at hvalue
  simp at hvalue
  exact hvalue

private theorem triangleTable_support {R : Equiv.Perm (I × Bool)} {r : City I n}
    {x : City I n → City I n → ℝ} (hn : 0 < n)
    (hx : SubtourFeasible x) (hv : Value r R x)
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (z : TriangleArc I n → ℕ) {u v : City I n}
    (hpos : 0 < triangleTable R z u v) : 0 < x u v := by
  unfold triangleTable at hpos
  have hex : ∃ e, 0 < if triangleEnds R e = (u, v) ∨
      triangleEnds R e = (v, u) then z e else 0 := by
    by_contra hnone
    push_neg at hnone
    have hz : (∑ e, if triangleEnds R e = (u, v) ∨
        triangleEnds R e = (v, u) then z e else 0) = 0 := by
      apply sum_eq_zero
      intro e _
      exact Nat.eq_zero_of_le_zero (hnone e)
    omega
  obtain ⟨e, he⟩ := hex
  split at he
  next hmatch =>
    rcases hmatch with hmatch | hmatch
    · rcases e with ⟨e, b⟩
      rcases e with e | p
      · rcases e with ⟨i, s⟩
        cases b <;> simp only [triangleEnds] at hmatch
        all_goals rcases Prod.ext_iff.mp hmatch with ⟨rfl, rfl⟩
        · rw [railStep_one hx hv hR]
          norm_num
        · rw [hx.symm, railStep_one hx hv hR]
          norm_num
      · cases b <;> simp only [triangleEnds] at hmatch
        all_goals rcases Prod.ext_iff.mp hmatch with ⟨rfl, rfl⟩
        · rw [port_arc_half (by omega) hx hv hR hsep]
          norm_num
        · rw [hx.symm, port_arc_half (by omega) hx hv hR hsep]
          norm_num
    · rcases e with ⟨e, b⟩
      rcases e with e | p
      · rcases e with ⟨i, s⟩
        cases b <;> simp only [triangleEnds] at hmatch
        all_goals rcases Prod.ext_iff.mp hmatch with ⟨rfl, rfl⟩
        · rw [hx.symm, railStep_one hx hv hR]
          norm_num
        · rw [railStep_one hx hv hR]
          norm_num
      · cases b <;> simp only [triangleEnds] at hmatch
        all_goals rcases Prod.ext_iff.mp hmatch with ⟨rfl, rfl⟩
        · rw [hx.symm, port_arc_half (by omega) hx hv hR hsep]
          norm_num
        · rw [port_arc_half (by omega) hx hv hR hsep]
          norm_num
  next hfalse => simp at he

private theorem triangleTable_walk {R : Equiv.Perm (I × Bool)} {r : City I n}
    {x : City I n → City I n → ℝ} (hn : 0 < n)
    (hx : SubtourFeasible x) (hv : Value r R x)
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (z : TriangleArc I n → ℕ)
    (hz : DirectedGap.Spanning (triangleEnds R) z) :
    (∀ u v, triangleTable R z u v = triangleTable R z v u) ∧
    (∀ u v, 0 < triangleTable R z u v → 0 < x u v) ∧
    ∀ g, PathSubtour.Nonconstant g →
      2 ≤ railCut (triangleTable R z) g ∧ Even (railCut (triangleTable R z) g) := by
  refine ⟨triangleTable_symm R z, fun u v =>
    triangleTable_support hn hx hv hR hsep z, ?_⟩
  intro g hg
  rw [triangleTable_cut]
  refine ⟨hz.2 g hg, ?_⟩
  have hraw : (DirectedGap.variation (triangleEnds R) z g : ℤ) +
      DirectedGap.flux (triangleEnds R) z g =
      2 * ∑ e, if g (triangleEnds R e).1 = true ∧
        g (triangleEnds R e).2 = false then (z e : ℤ) else 0 := by
    unfold DirectedGap.variation DirectedGap.flux
    rw [Nat.cast_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro e _
    cases g (triangleEnds R e).1 <;> cases g (triangleEnds R e).2
    all_goals norm_num [mul_add, add_mul]
    all_goals ring
  rw [hz.1 g, add_zero] at hraw
  have heq : DirectedGap.variation (triangleEnds R) z g =
      2 * ∑ e, if g (triangleEnds R e).1 = true ∧
        g (triangleEnds R e).2 = false then z e else 0 := by
    exact_mod_cast hraw
  rw [heq]
  exact even_two_mul _

private theorem triangleTable_count (hn : 0 < n)
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (hsep : ∀ p, R (R p) ≠ p) (z : TriangleArc I n → ℕ) :
    (∑ i, (
      railCapCount R (triangleTable R z) (i, false) +
      railCapCount R (triangleTable R z) (i, true) +
      ∑ t, railStepCount (triangleTable R z) i t)) =
      ∑ e, triangleWeight e * z e := by
  let F : I × Bool → ℕ := fun p => z (.inr p, false) + z (.inr p, true)
  have hcap : (∑ i, (
      railCapCount R (triangleTable R z) (i, false) +
      railCapCount R (triangleTable R z) (i, true))) = 2 * ∑ p, F p := by
    simp only [railCapCount]
    have hbase (e : I × Bool) :
        triangleTable R z (tip n e) (tip n (R e)) = F e := by
      exact triangleTable_base hn R hR hsep z (.inr e)
    simp_rw [hbase]
    change (∑ i, ((∑ e ∈ LineCore.side R (i, false), F e) +
      (∑ e ∈ LineCore.side R (i, true), F e))) = _
    simp_rw [LineCore.side_sum_symm hR]
    have hprod (G : I × Bool → ℕ) :
        (∑ i, (G (i, false) + G (i, true))) = ∑ p, G p := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      apply sum_congr rfl
      intro i _
      omega
    have hprodR : (∑ i, (F (R.symm (i, false)) + F (R.symm (i, true)))) =
        ∑ p, F p := by
      rw [hprod (fun p => F (R.symm p)), Equiv.sum_comp R.symm F]
    calc
      (∑ i, ((F (i, false) + F (R.symm (i, false))) +
          (F (i, true) + F (R.symm (i, true))))) =
          ∑ i, ((F (i, false) + F (i, true)) +
            (F (R.symm (i, false)) + F (R.symm (i, true)))) := by
              apply sum_congr rfl
              intro i _
              omega
      _ = (∑ i, (F (i, false) + F (i, true))) +
          ∑ i, (F (R.symm (i, false)) + F (R.symm (i, true))) :=
            sum_add_distrib
      _ = (∑ p, F p) + ∑ p, F p := by rw [hprod F, hprodR]
      _ = 2 * ∑ p, F p := by omega
  have hsplit : (∑ i, (
      railCapCount R (triangleTable R z) (i, false) +
      railCapCount R (triangleTable R z) (i, true) +
      ∑ t, railStepCount (triangleTable R z) i t)) =
      (∑ i, (railCapCount R (triangleTable R z) (i, false) +
        railCapCount R (triangleTable R z) (i, true))) +
      ∑ i, ∑ t, railStepCount (triangleTable R z) i t := by
    exact sum_add_distrib
  rw [hsplit]
  rw [hcap]
  simp only [railStepCount]
  have hstep (i : I) (t : Fin n) :
      triangleTable R z (i, t.castSucc) (i, t.succ) =
        z (.inl (i, t), false) + z (.inl (i, t), true) := by
    exact triangleTable_base hn R hR hsep z (.inl (i, t))
  simp_rw [hstep]
  have hrhs : (∑ e, triangleWeight e * z e) =
      (∑ i, ∑ t, (z (.inl (i, t), false) + z (.inl (i, t), true))) +
      2 * (∑ p, (z (.inr p, false) + z (.inr p, true))) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Fintype.sum_sum_type]
    simp only [triangleWeight, one_mul, Nat.reduceMul, sum_add_distrib, mul_add,
      mul_sum]
    have hstepF (b : Bool) :
        (∑ e : I × Fin n, z (.inl e, b)) =
          ∑ i, ∑ t, z (.inl (i, t), b) := by
      rw [Fintype.sum_prod_type]
    rw [hstepF false, hstepF true]
    ring
  rw [hrhs]
  dsimp only [F]
  simp only [sum_add_distrib]
  ring

private def triangleReverse (e : TriangleArc I n) : TriangleArc I n := (e.1, !e.2)

omit [Fintype I] [DecidableEq I] in
@[simp] private theorem triangleEnds_reverse (R : Equiv.Perm (I × Bool))
    (e : TriangleArc I n) :
    triangleEnds R (triangleReverse e) =
      ((triangleEnds R e).2, (triangleEnds R e).1) := by
  rcases e with ⟨e, b⟩
  rcases e with e | p <;> cases b <;> rfl

omit [Fintype I] [DecidableEq I] in
@[simp] private theorem triangleWeight_reverse (e : TriangleArc I n) :
    triangleWeight (triangleReverse e) = triangleWeight e := by
  rcases e with ⟨e, b⟩
  cases e <;> rfl

omit [Fintype I] [DecidableEq I] in
private theorem triangle_route_reverse (R : Equiv.Perm (I × Bool))
    {u v : City I n} {d : ℕ}
    (h : DirectedGap.route (triangleEnds R) triangleWeight u v d) :
    DirectedGap.route (triangleEnds R) triangleWeight v u d := by
  induction h with
  | refl u => exact DirectedGap.route.refl u
  | edge e =>
      simpa using (DirectedGap.route.edge (g := triangleEnds R)
        (w := triangleWeight) (triangleReverse e))
  | @trans u v z d₁ d₂ h₁ h₂ ih₁ ih₂ =>
      simpa [Nat.add_comm] using DirectedGap.route.trans ih₂ ih₁

omit [Fintype I] [DecidableEq I] in
private theorem triangle_route_zero_aux (R : Equiv.Perm (I × Bool))
    {u v : City I n} {d : ℕ}
    (h : DirectedGap.route (triangleEnds R) triangleWeight u v d)
    (hd : d = 0) : u = v := by
  induction h with
  | refl u => rfl
  | edge e =>
      rcases e with ⟨e, b⟩
      cases e <;> simp [triangleWeight] at hd
  | @trans u v z d₁ d₂ h₁ h₂ ih₁ ih₂ =>
      have h₁z : d₁ = 0 := by omega
      have h₂z : d₂ = 0 := by omega
      exact (ih₁ h₁z).trans (ih₂ h₂z)

omit [Fintype I] [DecidableEq I] in
private theorem triangle_route_zero (R : Equiv.Perm (I × Bool))
    {u v : City I n}
    (h : DirectedGap.route (triangleEnds R) triangleWeight u v 0) : u = v :=
  triangle_route_zero_aux R h rfl

omit [Fintype I] [DecidableEq I] in
private theorem triangle_route_one_aux (R : Equiv.Perm (I × Bool))
    {u v : City I n} {d : ℕ}
    (h : DirectedGap.route (triangleEnds R) triangleWeight u v d)
    (hd : d = 1) : u.1 = v.1 := by
  induction h with
  | refl u => omega
  | edge e =>
      rcases e with ⟨e, b⟩
      rcases e with e | p
      · cases b <;> rfl
      · simp [triangleWeight] at hd
  | @trans u v z d₁ d₂ h₁ h₂ ih₁ ih₂ =>
      rcases Nat.eq_zero_or_pos d₁ with h₁z | h₁p
      · exact congrArg Prod.fst (triangle_route_zero_aux R h₁ h₁z) |>.trans
          (ih₂ (by omega))
      · have h₂z : d₂ = 0 := by omega
        exact (ih₁ (by omega)).trans
          (congrArg Prod.fst (triangle_route_zero_aux R h₂ h₂z))

omit [Fintype I] [DecidableEq I] in
private theorem triangle_route_one (R : Equiv.Perm (I × Bool))
    {u v : City I n}
    (h : DirectedGap.route (triangleEnds R) triangleWeight u v 1) : u.1 = v.1 :=
  triangle_route_one_aux R h rfl

/-- The normalized shortest-path metric is optimal for the subtour point. -/
theorem exists_triangle_distance {R : Equiv.Perm (I × Bool)} {r : City I n}
    {x : City I n → City I n → ℝ}
    (hn : 0 < n) (hR : ∀ p, p.1 ≠ (R p).1)
    (hsep : ∀ p, R (R p) ≠ p)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (hx : SubtourFeasible x) (hv : Value r R x) :
    ∃ c : City I n → City I n → ℝ,
      (∀ u, c u u = 0) ∧
      (∀ u v, c u v = c v u) ∧
      (∀ u v, 0 ≤ c u v) ∧
      (∀ u v, u ≠ v → 0 < c u v) ∧
      (∀ u v w, c u w ≤ c u v + c v w) ∧
      (∀ i (s : Fin n), c (i, s.castSucc) (i, s.succ) = 1) ∧
      (∀ p, c (tip n p) (tip n (R p)) = 2) ∧
      objective c x = (Fintype.card I : ℝ) * (n + 2) ∧
      (∀ y, SubtourFeasible y →
        (Fintype.card I : ℝ) * (n + 2) ≤ objective c y) ∧
      ∀ L : ℕ,
        (∀ f : City I n → City I n → ℕ,
          (∀ u v, f u v = f v u) →
          (∀ u v, 0 < f u v → 0 < x u v) →
          (∀ g, PathSubtour.Nonconstant g →
            2 ≤ railCut f g ∧ Even (railCut f g)) →
          L ≤ ∑ i, (
            railCapCount R f (i, false) + railCapCount R f (i, true) +
            ∑ t, railStepCount f i t)) →
        ∀ a l, IsTour a l → (L : ℝ) ≤ pathCost c a l a := by
  obtain ⟨c, hc0, hcpos, hctri, hcedge, hcroute, hcmin, hctour⟩ :=
    DirectedGap.metricClosure (triangleEnds (n := n) R) triangleWeight
      triangleWeight_pos ⟨fun _ => 1, triangle_spanning R h4⟩
  have hcsymm (u v : City I n) : c u v = c v u := by
    obtain ⟨d, hd, hcd⟩ := hcroute u v
    obtain ⟨e, he, hce⟩ := hcroute v u
    apply le_antisymm
    · rw [hce]
      exact hcmin _ _ _ (triangle_route_reverse R he)
    · rw [hcd]
      exact hcmin _ _ _ (triangle_route_reverse R hd)
  have hcstep (i : I) (s : Fin n) : c (i, s.castSucc) (i, s.succ) = 1 := by
    apply le_antisymm
    · simpa [triangleEnds, triangleWeight] using hcedge (.inl (i, s), false)
    · apply hcpos
      intro he
      have hv := congrArg (fun z : City I n => z.2.val) he
      simp at hv
  have hccap (p : I × Bool) : c (tip n p) (tip n (R p)) = 2 := by
    apply le_antisymm
    · exact hcedge (.inr p, false)
    · obtain ⟨d, hd, hcd⟩ := hcroute (tip n p) (tip n (R p))
      have hdpos : 1 ≤ d := by
        have hp : tip n p ≠ tip n (R p) := by
          intro he
          exact hR p (congrArg (fun z : City I n => z.1) he)
        have ht := hcpos _ _ hp
        rw [hcd] at ht
        exact_mod_cast ht
      have hdne : d ≠ 1 := by
        intro he
        have hs := triangle_route_one R (he ▸ hd)
        exact hR p hs
      rw [hcd]
      exact_mod_cast (show 2 ≤ d by omega)
  have hcvalue : objective c x = (Fintype.card I : ℝ) * (n + 2) := by
    rw [hv c hcsymm]
    have hline (i : I) : line c (rails n i) = n := by
      rw [rails, line_ofFn]
      simp_rw [hcstep]
      simp
    simp_rw [hline]
    simp only [sum_const, card_univ, nsmul_eq_mul, portSum, portCity_rails, hccap]
    rw [Fintype.card_prod, Fintype.card_bool]
    push_cast
    ring
  have hcnonneg (u v : City I n) : 0 ≤ c u v := by
    by_cases h : u = v
    · subst v
      rw [hc0]
    · exact (hcpos u v h).trans' (by norm_num)
  refine ⟨c, hc0, hcsymm, hcnonneg, ?_, hctri, hcstep, hccap, hcvalue, ?_, ?_⟩
  · intro u v huv
    exact lt_of_lt_of_le (by norm_num) (hcpos u v huv)
  intro y hy
  let cross : City I n → City I n → ℝ :=
    fun u v => if u.1 ≠ v.1 then 1 else 0
  let low : City I n → City I n → ℝ :=
    fun u v => if u = v then 0 else 1 + cross u v
  have hlow (u v : City I n) : low u v ≤ c u v := by
    by_cases huv : u = v
    · subst v
      simp [low, hc0]
    by_cases hij : u.1 = v.1
    · simp [low, cross, huv, hij]
      exact hcpos u v huv
    · have htwo : 2 ≤ c u v := by
        obtain ⟨d, hd, hcd⟩ := hcroute u v
        have hdpos : 1 ≤ d := by
          have ht := hcpos u v huv
          rw [hcd] at ht
          exact_mod_cast ht
        have hdne : d ≠ 1 := by
          intro he
          exact hij (triangle_route_one R (he ▸ hd))
        rw [hcd]
        exact_mod_cast (show 2 ≤ d by omega)
      norm_num [low, cross, huv, hij]
      exact htwo
  have hbase : objective low y =
      (Fintype.card (City I n) : ℝ) + objective cross y := by
    have hone : objective (fun _ _ : City I n => (1 : ℝ)) y =
        Fintype.card (City I n) := by
      simpa using HalfCuts.objective_const hy 1
    rw [← hone]
    unfold objective
    rw [← mul_add]
    congr 1
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases huv : u = v
    · subst v
      simp [low, hy.diag_zero]
    · simp [low, huv]
      ring
  let A : I → Finset (City I n) := fun i => univ.filter fun u => u.1 = i
  have hI : 2 ≤ Fintype.card I := by
    let p : I × Bool := (r.1, false)
    have hne : r.1 ≠ (R p).1 := hR p
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨r.1, (R p).1, hne⟩⟩
  have hAne (i : I) : (A i).Nonempty :=
    ⟨(i, 0), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hAdis (i j : I) (hij : i ≠ j) : Disjoint (A i) (A j) := by
    rw [disjoint_left]
    intro u hui huj
    exact hij ((mem_filter.mp hui).2.symm.trans (mem_filter.mp huj).2)
  have hcross (i j : I) (hij : i ≠ j) (u : City I n) (hu : u ∈ A i)
      (v : City I n) (hv : v ∈ A j) : 1 ≤ cross u v := by
    have huv : u.1 ≠ v.1 := by
      rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]
      exact hij
    simp [cross, huv]
  have hgroups := HalfCuts.subtour_group_cost hy hI A hAne hAdis cross
    (fun u v => by by_cases h : u.1 = v.1 <;> simp [cross, h]) hcross
  have hcards : (∑ i, ((A i).card : ℝ)) = Fintype.card (City I n) := by
    simp only [A, card_filter, Nat.cast_sum]
    rw [sum_comm]
    simp
  rw [hcards] at hgroups
  have hmono := HalfCuts.objective_mono hy hlow
  have hcrosslb : (Fintype.card I : ℝ) ≤ objective cross y := by linarith
  calc
    (Fintype.card I : ℝ) * (n + 2) =
        Fintype.card (City I n) + Fintype.card I := by
          rw [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
    _ ≤ objective low y := by rw [hbase]; linarith
    _ ≤ objective c y := hmono
  intro L hL a l htour
  obtain ⟨z, hz, hcost⟩ := hctour a l htour
  obtain ⟨hsymm, hsupp, hcut⟩ := triangleTable_walk hn hx hv hR hsep z hz
  have hbound := hL (triangleTable R z) hsymm hsupp hcut
  rw [triangleTable_count hn R hR hsep z] at hbound
  rw [hcost]
  exact_mod_cast hbound

#print axioms exists_triangle_distance

end

end RailBridge.Subdivision
