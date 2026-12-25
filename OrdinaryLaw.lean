import AffordableTest
import RootBalance

/-!
# The ordinary price criterion as a distribution theorem

Select an arbitrary marked pair at each nonroot vertex. An ordinary
price reply for all prices gives one distribution for those marks
that meets the budget on each edge. The converse also holds.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4} {C : V → (E → Bool) → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

omit [Fintype E] in
/-- One marking can test the mean of a specified price. -/
theorem StarPrice.choose_mark {S : Finset E} {c : (E → Bool) → ℝ} (h : StarPrice S c)
    (hS : S.card = 4) :
    ∃ d : Fin 4 → E, Function.Injective d ∧ univ.image d = S ∧
      ∀ {I : Type} [Fintype I] (q : I → ℝ) (y : I → E → Bool), q ∈ stdSimplex ℝ I →
        (∀ i, Even (∑ a ∈ S, (y i a).toNat)) →
        sep q y (d 0) (d 1) = 2/3 →
        (∀ j, j ≠ 0 → sep q y (d 0) (d j) ≤ 2/3) → (∑ i, q i * c (y i)) ≤ 0 := by
  obtain ⟨a,b,f,ha,hb,hf,hab,haf,_,hp⟩ := h.pairs
  obtain ⟨d,hd,hi,h0,h1⟩ := order_marks S hS ha hb hab
  rw [← hi] at hf
  obtain ⟨j,_,he⟩ := mem_image.mp hf
  refine ⟨d,hd,hi,?_⟩
  intro I _ q y hq hy hm hu
  have hj : j ≠ 0 := fun h => haf (h0.symm.trans (h ▸ he))
  rw [h0,h1] at hm
  exact hp q y hq.1 hq.2 hy hm.ge (by rw [← h0,← he]; exact hu _ hj)

/-- All four root tests, for each choice of marks, have one common
distribution per test for the repair and separation inequalities. -/
theorem rooted_prices_iff_affordable (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u) :
    RootedPrices g u ↔
    ∀ (s : Fin 4) (d : V → Fin 4 → E),
      (∀ v, Function.Injective (d v)) → (∀ v, univ.image (d v) = star g v) →
      ∀ m : V → Fin 4, (∀ v, m v ≠ 0) →
      ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool) (H : I → Finset E),
        AffordableTest g u r s p x H ∧
        ∀ v, v ≠ u → sep p x (d v 0) (d v (m v)) = 2/3 ∧
          ∀ j, j ≠ 0 → sep p x (d v 0) (d v j) ≤ 2/3 := by
  constructor
  · intro hon s d hd hstar m hm
    let z (a : V × Fin 4) (y : E → Bool) := if a.1 = u then 0 else
      let t := cutState (y ∘ d a.1)
      if a.2 = 0 then 2 - 3 * stateDiff t (m a.1) else 3 * stateDiff t a.2 - 2
    obtain ⟨I,hI,p,x,H,h,hz⟩ := (affordable_iff g u r s z).mp (by
      intro w hw a ha
      let D (v : V) (y : E → Bool) := ∑ j, a (v,j) * z (v,j) y
      have h0 : D u = fun _ => 0 := by ext; simp [D,z]
      have hD (v : V) : StarPrice (star g v) (D v) := by
        by_cases hv : v = u
        · rw [hv,h0]
          exact StarPrice.zero (hg.degree u)
        have hb := (star_cone _ (hm v) (fun j => a (v,j)) (fun _ => ha _)).1
        exact ⟨d v,hd v,hstar v,_,hb,fun y => by simp only [D,z,if_neg hv]⟩
      obtain ⟨j,y,F,hy,hcost⟩ := test_of_reply hr hi (hon w hw D hD h0) s
      refine ⟨j,y,F,hy,?_⟩
      simp only [rowExcess,D,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat] at hcost
      simp only [Fintype.sum_prod_type]
      exact sub_nonpos.mp hcost)
    refine ⟨I,hI,p,x,H,h,?_⟩
    intro v hv
    have he (i) (j : Fin 4) (hj : j ≠ 0) : stateDiff (cutState (x i ∘ d v)) j =
        diff (x i (d v 0)) (x i (d v j)) := by
      have hh := h.even i v
      rw [← hstar v,sum_image (hd v).injOn] at hh
      exact stateDiff.read _ hh _ hj
    have hh := star_equalities h.mass (x := x) (d := d v) (hm v) (a := fun _ => 0)
      (Z := fun _ => 0) (fun _ => le_rfl) (by simp) (F := fun j => z (v,j)) (by
        intro i
        exact ⟨by simp [z,hv,he i _ (hm v)],fun j hj => by simp [z,hv,hj,he i _ hj]⟩)
        (fun j => hz (v,j)) (by simp)
    exact ⟨hh.1,fun j hj => (hh.2 j hj).1⟩
  intro hlaw w hw C hC h0
  by_contra hf
  obtain ⟨s,hs⟩ := test_of_failure hg hC hr hi hf
  choose d hd hd' hpay using fun v => (hC v).choose_mark (hg.degree v)
  obtain ⟨I,hI,p,x,H,h,hsep⟩ := hlaw s d hd hd' (fun _ => 1) (by simp)
  have hmean : (∑ i, p i * ∑ v, C v (x i)) ≤ 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_nonpos fun v _ => ?_
    by_cases hv : v = u
    · simp [hv,h0]
    exact hpay v p x h.mass (fun i => h.even i v) (hsep v hv).1 (hsep v hv).2
  obtain ⟨j,y,F,hy,hb⟩ := h.reply hw (c := fun y => ∑ v, C v y) hmean
  have hh := hs j y F hy
  simp only [rowExcess,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at hh
  exact (not_lt.mpr hb) (sub_pos.mp hh)

/-- At one vertex choose any mark. Fix the prices at all other
vertices. The same distribution pays each of these prices. -/
theorem RootedPrices.with_mark (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (s : Fin 4)
    {t : V} (ht : t ≠ u) (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v))
    (hu : C u = fun _ => 0) {q : Fin 4 → E} (hq : Function.Injective q)
    (hq' : univ.image q = star g t) {j : Fin 4} (hj : j ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool) (H : I → Finset E),
      AffordableTest g u r s p x H ∧
      (∀ v, v ≠ t → (∑ i, p i * C v (x i)) ≤ 0) ∧
      sep p x (q 0) (q j) = 2/3 ∧ ∀ a, a ≠ 0 → sep p x (q 0) (q a) ≤ 2/3 := by
  let D (v : V) := if v = t then fun _ : E → Bool => (0:ℝ) else C v
  have hD (v) : StarPrice (star g v) (D v) := by
    by_cases hv : v = t
    · simpa [D,hv] using StarPrice.zero (hg.degree t)
    simpa [D,hv] using hC v hv
  choose a ha ha' hpay using fun v => (hD v).choose_mark (hg.degree v)
  let d (v) := if v = t then q else a v
  let m (v : V) := if v = t then j else (1:Fin 4)
  have hd (v) : Function.Injective (d v) := by unfold d; split; exact hq; exact ha v
  have hd' (v) : univ.image (d v) = star g v := by
    unfold d
    split
    next hv => exact hv.symm ▸ hq'
    exact ha' v
  obtain ⟨I,hI,p,x,H,h,hsep⟩ :=
    (rooted_prices_iff_affordable hg hr hi).mp hp s d hd hd' m (by
      intro v; unfold m; split; exact hj; decide)
  refine ⟨I,hI,p,x,H,h,?_,by simpa [d,m] using hsep t ht⟩
  intro v hv
  by_cases hb : v = u
  · simp [hb,hu]
  have hs := hsep v hb
  simp only [d,m,if_neg hv] at hs
  simpa only [D,if_neg hv] using hpay v p x h.mass (fun i => h.even i v) hs.1 hs.2

#print axioms rooted_prices_iff_affordable
#print axioms RootedPrices.with_mark

end
end RailBridge.Paired
