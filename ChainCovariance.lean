import ChainDegree
import ChainGuard
import ChainTest

/-!
The data near marked vertices give the value of each rooted monomial of low degree.
Its covariance with each test polynomial then vanishes.
-/

namespace TerminalChains
open Finset OddConditioning

variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
  {τ : V → V} {A : Finset V} {S P : Finset (V × V)} {d p : ℕ}

omit [Fintype V] in
private theorem union_eq_of_reversed (P S : Finset (V × V))
    (f : Finset (V × V) → ℝ)
    (hf : ∀ U u v, f (insert (u,v) U) = f (insert (v,u) U))
    (h : ∀ e ∈ S, e ∈ P ∨ (e.2,e.1) ∈ P) :
    f (P ∪ S) = f P := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [union_insert]
    have hr := ih fun e' he' => h _ (mem_insert_of_mem he')
    rcases e with ⟨u,v⟩
    rcases h (u,v) (mem_insert_self _ _) with hx | hx
    · rw [insert_eq_of_mem (mem_union_left S hx),hr]
    · rw [hf,insert_eq_of_mem (mem_union_left S hx),hr]

/-- The determinant of the two conditional tests, without division by a mass. -/
noncomputable def covariance (m : Finset (V × V) → ℝ) (R : T → Finset (V × V)) (y : T → ℝ)
    (P S : Finset (V × V)) : ℝ :=
  m P * tilt R y m (P ∪ S) - tilt R y m P * m (P ∪ S)

theorem weighted_invalid (R : T → Finset (V × V)) (y : T → ℝ)
    (p : ℕ) (h : ¬ Valid τ S) : weighted R y (sideMoment τ p) S = 0 := by
  rw [weighted_eq]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [sideMoment_invalid _ (fun hs => h (hs.mono (subset_union_left))),mul_zero]

private theorem covariance_zero (R : T → Finset (V × V)) (y : T → ℝ)
    (p : ℕ) (h : ¬ Valid τ (P ∪ S)) :
    covariance (sideMoment τ p) R y P S = 0 := by
  have he : tilt R y (sideMoment τ p) (P ∪ S) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [sideMoment_invalid _ (fun hs => h (hs.mono (subset_union_left))),mul_zero]
  rw [covariance,he,sideMoment_invalid _ h,mul_zero,mul_zero,sub_self]

/-- Invalid sets and rooted sets of bounded size have zero covariance. -/
theorem covariance_vanish (hτ : Function.Involutive τ) (hA : ∀ x ∈ A, τ x ∈ A)
    (p : ℕ) (R : T → Finset (V × V)) (y : T → ℝ)
    (hg : ∀ x ∈ A, Guard τ P x d) :
    (∀ S, ¬ Valid τ S → covariance (sideMoment τ p) R y P S = 0) ∧
    (∀ S, Rooted τ A S → S.card ≤ d → covariance (sideMoment τ p) R y P S = 0) := by
  refine ⟨fun S h => covariance_zero R y p (fun h' => h (h'.mono subset_union_right)),?_⟩
  intro S hr hs
  by_cases hm : Valid τ (P ∪ S)
  · have ha := rooted_edges_guarded hτ hA hr hs hg hm.1
    have hb := sideMoment_swap τ p
    unfold covariance
    rw [union_eq_of_reversed P S _ (fun U => tilt_swap hb U) ha,
        union_eq_of_reversed P S _ hb ha, mul_comm, sub_self]
  exact covariance_zero _ _ _ hm

omit [Fintype V] in
theorem covariance_swap (m : Finset (V × V) → ℝ) (R : T → Finset (V × V))
    (y : T → ℝ) (P : Finset (V × V))
    (hs : ∀ U u v, m (insert (u,v) U) = m (insert (v,u) U))
    (S : Finset (V × V)) (u v : V) :
    covariance m R y P (insert (u,v) S) = covariance m R y P (insert (v,u) S) := by
  rw [covariance,covariance,union_insert,union_insert,hs _ u v,tilt_swap hs _ u v]

theorem covariance_row {m : Finset (V × V) → ℝ} {K : ℕ}
    {R : T → Finset (V × V)} (y : T → ℝ) (hR : ∀ i, (R i).card ≤ d)
    (hm : ∀ U, U.card < K → ∀ u, ∑ v, m (insert (u,v) U) = m U)
    (hb : P.card + 2*d ≤ K) (hs : S.card < d) (u : V) :
    ∑ v, covariance m R y P (insert (u,v) S) = covariance m R y P S := by
  have ht := card_union_le P S
  unfold covariance
  simp only [union_insert,sum_sub_distrib,← mul_sum]
  rw [tilt_row hR hm _ (by omega), hm _ (by omega)]


omit [Fintype V] in
private theorem tilt_rename (R : T → Finset (V × V)) (y : T → ℝ)
    (m : Finset (V × V) → ℝ) (σ : Equiv.Perm V)
    (hm : ∀ U, m (U.image (σ.prodCongr σ)) = m U)
    (hi : ∀ U : Finset (V × V), tilt R y m (U.image (σ.prodCongr σ)) = tilt R y m U)
    (P : Finset (V × V)) :
    ∑ i, y i * m (P ∪ (R i).image (σ.prodCongr σ)) = tilt R y m P := by
  let U := P.image (σ.symm.prodCongr σ.symm)
  have hu : U.image (σ.prodCongr σ) = P := by
    unfold U
    rw [image_image]
    have he : (σ.prodCongr σ) ∘ (σ.symm.prodCongr σ.symm) = id := by
      funext ⟨x,y⟩
      simp
    rw [he,image_id]
  have hz := hi U
  rw [hu] at hz
  rw [hz]
  refine sum_congr rfl fun i _ => ?_
  have he := hm (U ∪ R i)
  rw [image_union,hu] at he
  rw [he]

omit [Fintype V] in
/-- The pairing with an invariant test has the same value for each representative. -/
theorem covariance_sum (R : T → Finset (V × V)) (y : T → ℝ)
    (m : Finset (V × V) → ℝ) (σ : Equiv.Perm V)
    (hm : ∀ U, m (U.image (σ.prodCongr σ)) = m U)
    (hi : ∀ U : Finset (V × V), tilt R y m (U.image (σ.prodCongr σ)) = tilt R y m U)
    (P : Finset (V × V)) :
    ∑ i, y i * covariance m R y P ((R i).image (σ.prodCongr σ)) =
      m P * weighted R y m P - (tilt R y m P)^2 := by
  have htilt :
      ∑ i, y i * tilt R y m (P ∪ (R i).image (σ.prodCongr σ)) = weighted R y m P := by
    unfold tilt
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ j, y j * ∑ i, y i * m (P ∪ R j ∪ (R i).image (σ.prodCongr σ)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [union_right_comm]
        ring
      _ = _ := by
        simp only [tilt_rename R y m σ hm hi]
        rfl
  simp only [covariance,mul_sub,sum_sub_distrib]
  congr 1
  · rw [← htilt,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rw [sq]
    have ht := tilt_rename R y m σ hm hi P
    calc
      _ = tilt R y m P * ∑ i, y i * m (P ∪ (R i).image (σ.prodCongr σ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = _ := by rw [ht]

#print axioms covariance_sum
#print axioms covariance_vanish
#print axioms covariance_row

end TerminalChains
