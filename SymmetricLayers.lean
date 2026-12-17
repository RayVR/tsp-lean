import DirectedSystems
import LayerCycle
import StandardSOS
import SAEquivalence

/-!
# Symmetric Layer Moments

An orientation map gives symmetric TSP moments from the directed moments.
-/

namespace SymmetricLayers

open Finset LiteralLifting Localizing
open DirectedGap LiftedSubtour SubtourSquares

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]
variable {L : ℕ} [NeZero L]

abbrev City := E × Fin L
abbrev Arc := City (E := E) (L := L) × City (E := E) (L := L)

/-- An arc points from one layer to the next layer. -/
def Forward (e : Arc (E := E) (L := L)) : Prop := e.1.2 + 1 = e.2.2

/-- Select the direction that can agree with a layered assignment. -/
def orient (e : Arc (E := E) (L := L)) : Arc (E := E) (L := L) :=
  if e.1.2 + 1 = e.2.2 then e else (e.2,e.1)

/-- Pull directed moments through the layer orientation. -/
def pull (m : Finset (Arc (E := E) (L := L)) → ℝ)
    (U : Finset (Arc (E := E) (L := L))) : ℝ := m (U.image orient)

omit [Fintype E] [DecidableEq E] in
private theorem forward_asymm (hL : 3 ≤ L) {u v : City (E := E) (L := L)}
    (h : Forward (u,v)) : ¬Forward (v,u) := by
  change u.2 + 1 = v.2 at h
  intro hrev
  change v.2 + 1 = u.2 at hrev
  have htwo : (2 : Fin L) ≠ 0 := by
    have h2lt : (0 : Fin L) < (2 : Fin L) := by
      change 0 < 2 % L
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    exact h2lt.ne'
  have hcycle : u.2 + 2 = u.2 := by
    calc
      u.2 + 2 = (u.2 + 1) + 1 := by ring
      _ = v.2 + 1 := by rw [h]
      _ = u.2 := hrev
  apply htwo
  apply add_left_cancel (a := u.2)
  rw [add_zero]
  exact hcycle

omit [Fintype E] [DecidableEq E] in
private theorem layered_forbidden (σ π : Equiv.Perm E) (S : Finset (Fin L))
    {e : Arc (E := E) (L := L)} (he : ¬Forward e) : layered σ π S e.1 ≠ e.2 := by
  intro h
  exact he (congrArg Prod.snd h)

/-- A moment is zero if an arc does not go to the next layer. -/
theorem arcMoment_insert_forbidden (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (n : ℕ)
    {e : Arc (E := E) (L := L)} (he : ¬Forward e)
    (U : Finset (Arc (E := E) (L := L))) :
    arcMoment (fun S => layered σ π S) μ n (insert e U) = 0 := by
  unfold arcMoment
  split_ifs
  · have hz : (fun S => pointMoments (hit (layered σ π S)) (insert e U)) = 0 := by
      funext S
      rw [DirectedGap.hit_insert]
      simp [DirectedGap.hit, layered_forbidden σ π S he]
    rw [hz, map_zero]
  · rfl

omit [Fintype E] in
private theorem pull_insert (m : Finset (Arc (E := E) (L := L)) → ℝ)
    (e : Arc (E := E) (L := L)) (U : Finset (Arc (E := E) (L := L))) :
    pull m (insert e U) = m (insert (orient e) (U.image orient)) := by
  simp [pull]

private theorem pull_insert_symm (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (n : ℕ)
    (U : Finset (Arc (E := E) (L := L))) (u v : City (E := E) (L := L)) :
    pull (arcMoment (fun S => layered σ π S) μ n) (insert (u,v) U) =
      pull (arcMoment (fun S => layered σ π S) μ n) (insert (v,u) U) := by
  rw [pull_insert, pull_insert]
  by_cases huv : Forward (u,v)
  · have hvu := forward_asymm hL huv
    have huv' : u.2 + 1 = v.2 := huv
    have hvu' : ¬v.2 + 1 = u.2 := hvu
    simp [orient, huv', hvu']
  · by_cases hvu : Forward (v,u)
    · have huv' : ¬u.2 + 1 = v.2 := huv
      have hvu' : v.2 + 1 = u.2 := hvu
      simp [orient, huv', hvu']
    · have huv' : ¬u.2 + 1 = v.2 := huv
      have hvu' : ¬v.2 + 1 = u.2 := hvu
      simp only [orient, huv', hvu', ↓reduceIte]
      rw [arcMoment_insert_forbidden σ π μ n hvu,
        arcMoment_insert_forbidden σ π μ n huv]

private theorem pull_insert_diag (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (n : ℕ)
    (U : Finset (Arc (E := E) (L := L))) (u : City (E := E) (L := L)) :
    pull (arcMoment (fun S => layered σ π S) μ n) (insert (u,u) U) = 0 := by
  rw [pull_insert]
  have hnot : ¬Forward (u,u) := by
    intro h
    exact forward_asymm hL h h
  rw [show orient (u,u) = (u,u) by simp [orient,Forward] ]
  exact arcMoment_insert_forbidden σ π μ n hnot _

private theorem pull_insert_eq_add (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (n : ℕ)
    (U : Finset (Arc (E := E) (L := L))) (u v : City (E := E) (L := L)) :
    pull (arcMoment (fun S => layered σ π S) μ n) (insert (u,v) U) =
      arcMoment (fun S => layered σ π S) μ n (insert (u,v) (U.image orient)) +
        arcMoment (fun S => layered σ π S) μ n (insert (v,u) (U.image orient)) := by
  rw [pull_insert]
  by_cases huv : Forward (u,v)
  · have hvu := forward_asymm hL huv
    rw [arcMoment_insert_forbidden σ π μ n hvu]
    have huv' : u.2 + 1 = v.2 := huv
    simp [orient,huv']
  · by_cases hvu : Forward (v,u)
    · rw [arcMoment_insert_forbidden σ π μ n huv]
      have huv' : ¬u.2 + 1 = v.2 := huv
      have hvu' : v.2 + 1 = u.2 := hvu
      simp [orient,huv',hvu']
    · have huv' : ¬u.2 + 1 = v.2 := huv
      simp only [orient,huv',↓reduceIte]
      rw [arcMoment_insert_forbidden σ π μ n hvu,
        arcMoment_insert_forbidden σ π μ n huv]
      simp

omit [Fintype E] in
private theorem eval_pull (m : Finset (Arc (E := E) (L := L)) → ℝ)
    (U : Finset (Arc (E := E) (L := L))) (N : List (Arc (E := E) (L := L))) :
    eval (pull m) U N = eval m (U.image orient) (N.map orient) := by
  induction N generalizing U with
  | nil => rfl
  | cons e N ih => simp [eval,ih,pull,image_insert]

private theorem eval_pull_insert_eq_add (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (n : ℕ)
    (U : Finset (Arc (E := E) (L := L))) (N : List (Arc (E := E) (L := L)))
    (u v : City (E := E) (L := L)) :
    eval (pull (arcMoment (fun S => layered σ π S) μ n)) (insert (u,v) U) N =
      eval (arcMoment (fun S => layered σ π S) μ n)
          (insert (u,v) (U.image orient)) (N.map orient) +
        eval (arcMoment (fun S => layered σ π S) μ n)
          (insert (v,u) (U.image orient)) (N.map orient) := by
  rw [← eval_insert, eval_congr (fun T _ => pull_insert_eq_add hL σ π μ n T u v),
    eval_add]
  change eval (pull (fun A => arcMoment (fun S => layered σ π S) μ n (insert (u,v) A))) U N +
      eval (pull (fun A => arcMoment (fun S => layered σ π S) μ n (insert (v,u) A))) U N = _
  rw [eval_pull, eval_pull, eval_insert, eval_insert]

omit [DecidableEq E] [NeZero L] in
private theorem symCut_eq {x : City (E := E) (L := L) → City (E := E) (L := L) → ℝ}
    (f : City (E := E) (L := L) → Bool) :
    (1 / 2 : ℝ) * ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), (x u v + x v u) =
      outMass f x + ∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0 := by
  have hswap :
      (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), x v u) =
        ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), x u v := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : f u = f v
    · simp [h]
    · have hr : ¬f v = f u := fun e => h e.symm
      simp [h,hr]
  have hsumadd :
      (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), (x u v + x v u)) =
        (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), x u v) +
          ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), x v u := by
    rw [← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← sum_add_distrib]
  rw [hsumadd, hswap]
  unfold outMass
  have hsplit :
      (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), x u v) =
        (∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0) +
          ∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0 := by
    rw [← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [sum_filter, ← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    cases f u <;> cases f v <;> simp
  rw [hsplit]
  ring

/-- A symmetric first moment is the sum of the two directed first moments. -/
theorem pull_singleton_eq_add (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (n : ℕ)
    (u v : City (E := E) (L := L)) :
    pull (arcMoment (fun S => layered σ π S) μ n) {(u,v)} =
      arcMoment (fun S => layered σ π S) μ n {(u,v)} +
        arcMoment (fun S => layered σ π S) μ n {(v,u)} := by
  change pull (arcMoment (fun S => layered σ π S) μ n) (insert (u,v) ∅) =
    arcMoment (fun S => layered σ π S) μ n (insert (u,v) ∅) +
      arcMoment (fun S => layered σ π S) μ n (insert (v,u) ∅)
  by_cases huv : Forward (u,v)
  · have hvu := forward_asymm hL huv
    rw [arcMoment_insert_forbidden σ π μ n hvu ∅]
    unfold pull
    have huv' : u.2 + 1 = v.2 := huv
    simp [orient, huv']
  · by_cases hvu : Forward (v,u)
    · rw [arcMoment_insert_forbidden σ π μ n huv ∅]
      unfold pull
      have huv' : ¬u.2 + 1 = v.2 := huv
      have hvu' : v.2 + 1 = u.2 := hvu
      simp [orient, huv', hvu']
    · rw [arcMoment_insert_forbidden σ π μ n huv ∅,
        arcMoment_insert_forbidden σ π μ n hvu ∅]
      unfold pull
      have huv' : ¬u.2 + 1 = v.2 := huv
      simp [orient, huv']
      exact arcMoment_insert_forbidden σ π μ n hvu ∅

/-- A directed Sherali-Adams witness gives a symmetric signed witness. -/
theorem signed_of_directedSA (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) {t : ℕ}
    (h : DirectedSA t (arcMoment (fun S => layered σ π S) μ (t+1))) :
    Signed t (pull (arcMoment (fun S => layered σ π S) μ (t+1))) where
  normalized := by simpa [pull] using h.normalized
  tests := by
    intro U N hbudget
    let m := arcMoment (fun S => layered σ π S) μ (t+1)
    let q : ℝ := eval m (U.image orient) (N.map orient)
    let x : City (E := E) (L := L) → City (E := E) (L := L) → ℝ :=
      fun u v => eval m (insert (u,v) (U.image orient)) (N.map orient)
    have himage : (U.image orient).card + (N.map orient).length ≤ t := by
      rw [List.length_map]
      exact Nat.add_le_add_right card_image_le N.length |>.trans hbudget
    have hd := h.tests (U.image orient) (N.map orient) himage
    have hq : eval (pull m) U N = q := eval_pull m U N
    have hx (u v : City (E := E) (L := L)) :
        eval (pull m) (insert (u,v) U) N = x u v + x v u := by
      exact eval_pull_insert_eq_add hL σ π μ (t+1) U N u v
    have hxo (u v : City (E := E) (L := L)) :
        eval (pull m) (insert (u,v) U) N = x (orient (u,v)).1 (orient (u,v)).2 := by
      rw [eval_pull,image_insert]
    rw [hq]
    refine {
      nonneg_q := hd.1.nonneg_q
      nonneg_x := fun u v => by rw [hx]; exact add_nonneg (hd.1.box u v).1 (hd.1.box v u).1
      le_q := fun u v => by rw [hxo]; exact (hd.1.box _ _).2
      symm := fun u v => by
        rw [← eval_insert, ← eval_insert]
        exact eval_congr fun T _ => pull_insert_symm hL σ π μ (t+1) T u v
      diag := fun u => by
        rw [← eval_insert, ← eval_zero U N]
        exact eval_congr fun T _ => pull_insert_diag hL σ π μ (t+1) T u
      row_sum := fun u => by
        calc
          (∑ v, eval (pull m) (insert (u,v) U) N) = ∑ v, (x u v + x v u) :=
            Finset.sum_congr rfl fun v _ => hx u v
          _ = (∑ v, x u v) + ∑ v, x v u := by rw [sum_add_distrib]
          _ = q + q := by rw [hd.2.1 u, hd.2.2 u]
          _ = 2 * q := by ring
      subtour := fun f hf => by
        have hout := hd.1.outCut f hf
        have hin := hd.1.inCut f hf
        have hsum :
            (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v),
              eval (pull m) (insert (u,v) U) N) =
              ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), (x u v + x v u) := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          exact hx u v
        rw [hsum, symCut_eq]
        change q ≤ outMass f x at hout
        change q ≤ (∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0) at hin
        linarith
    }

/-- The directed lift also gives a standard unordered Sherali-Adams witness. -/
theorem standardSA_of_directedSA [LinearOrder (City (E := E) (L := L))]
    (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) {t : ℕ}
    (h : DirectedSA t (arcMoment (fun S => layered σ π S) μ (t+1))) :
    StandardSA.Feasible t
      (StandardSA.ofOrdered t (pull (arcMoment (fun S => layered σ π S) μ (t+1)))) := by
  have heq : (instDecidableEqProd : DecidableEq (City (E := E) (L := L))) =
      LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hs := signed_of_directedSA hL σ π μ h
  rw [heq] at hs
  rw [heq]
  exact StandardSA.of_signed hs

omit [Fintype E] in
private theorem pull_psd {r : ℕ} {m : Finset (Arc (E := E) (L := L)) → ℝ}
    (h : PSD r m) : PSD r (pull m) := by
  intro T _ S y hS
  have hp := h T (fun i => (S i).image orient) y
    (fun i => card_image_le.trans (hS i))
  simpa only [pull, image_union] using hp

omit [Fintype E] [NeZero L] in
private theorem psd_add {r : ℕ} {a b : Finset (Arc (E := E) (L := L)) → ℝ}
    (ha : PSD r a) (hb : PSD r b) : PSD r (fun U => a U + b U) := by
  intro T _ S y hS
  have h₁ := ha T S y hS
  have h₂ := hb T S y hS
  simp_rw [mul_add, sum_add_distrib]
  exact add_nonneg h₁ h₂

omit [DecidableEq E] [NeZero L] in
private theorem outMass_not (f : City (E := E) (L := L) → Bool)
    (x : City (E := E) (L := L) → City (E := E) (L := L) → ℝ) :
    outMass (fun u => !f u) x =
      ∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0 := by
  unfold outMass
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  cases hu : f u <;> cases hv : f v <;> simp [hu,hv]

private theorem residual_eq (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (n : ℕ)
    (f : City (E := E) (L := L) → Bool)
    (U : Finset (Arc (E := E) (L := L))) :
    subtourResidual (pull (arcMoment (fun S => layered σ π S) μ n)) f U =
      (outMass f (fun u v => arcMoment (fun S => layered σ π S) μ n
          (insert (u,v) (U.image orient))) -
        arcMoment (fun S => layered σ π S) μ n (U.image orient)) +
      (outMass (fun u => !f u) (fun u v => arcMoment (fun S => layered σ π S) μ n
          (insert (u,v) (U.image orient))) -
        arcMoment (fun S => layered σ π S) μ n (U.image orient)) := by
  let m := arcMoment (fun S => layered σ π S) μ n
  let x : City (E := E) (L := L) → City (E := E) (L := L) → ℝ :=
    fun u v => m (insert (u,v) (U.image orient))
  unfold subtourResidual linearResidual
  change -2 * pull m U +
      ∑ e ∈ SubtourSquares.cutEdges f, (1 / 2 : ℝ) * pull m (insert e U) = _
  rw [SubtourSquares.sum_cutEdges f (fun i j => (1 / 2 : ℝ) * pull m (insert (i,j) U))]
  have hfactor :
      (∑ i, ∑ j ∈ univ.filter (fun j => f i ≠ f j),
        (1 / 2 : ℝ) * pull m (insert (i,j) U)) =
        (1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.filter (fun j => f i ≠ f j),
          pull m (insert (i,j) U) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  rw [hfactor]
  have hsum :
      (∑ i, ∑ j ∈ univ.filter (fun j => f i ≠ f j),
        pull m (insert (i,j) U)) =
        ∑ i, ∑ j ∈ univ.filter (fun j => f i ≠ f j), (x i j + x j i) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact pull_insert_eq_add hL σ π μ n U i j
  rw [hsum, symCut_eq, outMass_not]
  change -2 * m (U.image orient) +
      (outMass f x + ∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0) = _
  ring

/-- A directed sum-of-squares witness gives symmetric TSP moments. -/
theorem subtourSOS_of_directedSOS (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) {d : ℕ}
    (h : DirectedSOS (d+1) (arcMoment (fun S => layered σ π S) μ (2*(d+1)))) :
    SubtourSOS d (pull (arcMoment (fun S => layered σ π S) μ (2*(d+1)))) := by
  let m := arcMoment (fun S => layered σ π S) μ (2*(d+1))
  refine {
    norm := by simpa [pull,m] using h.normalized
    psd := pull_psd h.psd
    subtour_psd := fun f hf => by
      let f' : City (E := E) (L := L) → Bool := fun u => !f u
      have hf' : ∃ a b, f' a ≠ f' b := by
        obtain ⟨a,b,hab⟩ := hf
        exact ⟨a,b,fun hnot => hab (Bool.not_inj hnot)⟩
      have hp : PSD d (fun U =>
          (outMass f (fun u v => m (insert (u,v) U)) - m U) +
            (outMass f' (fun u v => m (insert (u,v) U)) - m U)) := by
        have h₁ := h.cuts f hf
        have h₂ := h.cuts f' hf'
        simpa [f'] using psd_add h₁ h₂
      have hpull := pull_psd hp
      convert hpull using 1
      funext U
      exact residual_eq hL σ π μ (2*(d+1)) f U
    symm := fun U _ u v => pull_insert_symm hL σ π μ (2*(d+1)) U u v
    diag := fun U _ u => pull_insert_diag hL σ π μ (2*(d+1)) U u
    row_sum := fun U hU u => by
      have hdegree := h.degree (U.image orient) (by
        have hi := card_image_le (f := orient) (s := U)
        omega) u
      calc
        (∑ v, pull m (insert (u,v) U)) = ∑ v, (m (insert (u,v) (U.image orient)) +
            m (insert (v,u) (U.image orient))) :=
          Finset.sum_congr rfl fun v _ => pull_insert_eq_add hL σ π μ (2*(d+1)) U u v
        _ = (∑ v, m (insert (u,v) (U.image orient))) +
            ∑ v, m (insert (v,u) (U.image orient)) := by rw [sum_add_distrib]
        _ = m (U.image orient) + m (U.image orient) := by rw [hdegree.2.1,hdegree.2.2]
        _ = 2 * pull m U := by simp [pull]; ring
  }

/-- The symmetric lift gives each standard sum-of-squares order through `d + 1`. -/
theorem standardSOS_of_directedSOS [LinearOrder (City (E := E) (L := L))]
    (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) {d r : ℕ}
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hbound : r ≤ d+1)
    (h : DirectedSOS (d+1) (arcMoment (fun S => layered σ π S) μ (2*(d+1)))) :
    StandardSOS.Feasible r (StandardSOS.ofOrdered r
      (pull (arcMoment (fun S => layered σ π S) μ (2*(d+1)))) ) := by
  have heq : (instDecidableEqProd : DecidableEq (City (E := E) (L := L))) =
      LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hs := subtourSOS_of_directedSOS hL σ π μ h
  rw [heq] at hs
  rw [heq]
  exact StandardSOS.of_subtourSOS hd hr hbound hs

#print axioms pull_singleton_eq_add
#print axioms arcMoment_insert_forbidden
#print axioms signed_of_directedSA
#print axioms standardSA_of_directedSA
#print axioms subtourSOS_of_directedSOS
#print axioms standardSOS_of_directedSOS

end

end SymmetricLayers
