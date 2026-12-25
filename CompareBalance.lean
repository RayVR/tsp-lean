import RootBalance
import LiveRoot

/-!
# The repair optimum for ordinary stars

All test triples can enter the distribution. No constraint fixes a matching,
an omitted edge or the frequency of a single edge color.
A comparison on an atom that passes the ordinary tests must have positive
price. Its separation probability must equal two thirds.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {f : E} {r : Fin 4 → E} {s k : Fin 4}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem comparison_mean {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I) (x : I → E → Bool)
    (e f : E) :
    (∑ i, p i * (2 - 3 * diff (x i e) (x i f))) = 2 - 3 * sep p x e f := by
  simp only [sep,rate,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul,
    mul_left_comm (p _) (3:ℝ),← mul_sum]

/-- The lower bound for individual triples includes the excess
of the optimal repair rate over one sixth. -/
theorem BalancedTest.excess {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {ρ : ℝ} {L : (E → Bool) → ℝ}
    (h : BalancedTest g u r s w (fun y => (∑ v, C v y) + L y) ρ p x H)
    {j y F} (hy : testRows g u r s j y F) :
    3 * (6 * ρ - 1) ≤ ∑ i, (rowExcess w C (y i) (F i) + L (y i)) := by
  have hh := h.lower j y F hy
  simp only [rowExcess,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,h.prices.2] at hh ⊢
  linarith only [hh]

theorem BalancedTest.blocked {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {ρ : ℝ} (h : BalancedTest g u r s w (fun y => ∑ v, C v y) ρ p x H) :
    blocked g u r w C s := by
  intro j y F hy
  have hh := h.lower j y F hy
  simp only [rowExcess,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,h.prices.2]
  linarith only [hh,h.high]

variable (h4 : 4 ≤ Fintype.card V) (hg : Quartic g) (hl : ∀ d, (g d).1 ≠ (g d).2)
    (h6 : SixCuts g) (hr : Function.Injective r) (hi : univ.image r = star g u)
include h4 hg hl h6 hr hi

/-- At zero edge prices, the comparison and all ordinary star charges
have a simultaneous solution. Only the split sum matters at the second star. -/
theorem unpriced_comparison (s : Fin 4) (ht : t ≠ u) (he : r k ≠ f) (hf : f ∈ star g t)
    (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v))
    (hc : ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = star g t ∧
      ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ x, C t x = z (cutState (x ∘ p)))
    (h0 : C u = fun _ => 0) (γ : ℝ) :
    ∃ j y F, testRows g u r s j y F ∧
      (∑ i, ((∑ v, C v (y i)) + γ * (2 - 3 * diff (y i (r k)) (y i f)))) ≤ 0 := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,y,F,hy,hd,hpay⟩ := cyclic_comparison h4 hg hl h6 u t
    (w := fun _ => 0) (.inl fun _ => rfl) hr hi k s (.inr ⟨ht,he,hf⟩)
    (fun _ => le_rfl) hC (fun _ => hc) h0
  have hd' : ∑ i, diff (y i (r k)) (y i f) = 2 := by
    simpa [diff] using congrArg (Nat.cast : ℕ → ℝ) hd
  refine ⟨j,y,F,hy,?_⟩
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,hd',sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  simpa [rowExcess] using hpay

/-- A failure of an ordinary root test admits optimal prices and
a distribution with simultaneous equality at all paid edges. -/
theorem ordinary_balance (hw : ∀ e, 0 ≤ w e)
    (hC : ∀ v, StarPrice (star g v) (C v)) (h0 : C u = fun _ => 0)
    (hb : blocked g u r w C s) :
    ∃ (W : E → ℝ) (D : V → (E → Bool) → ℝ) (ρ : ℝ)
      (J : Type) (_ : Fintype J) (p : J → ℝ) (x : J → E → Bool) (H : J → Finset E),
      (∀ v, StarPrice (star g v) (D v)) ∧ D u = (fun _ => 0) ∧
      BalancedTest g u r s W (fun y => ∑ v, D v y) ρ p x H ∧ TightStars g {u} D p x := by
  letI : Nonempty E := ⟨r 0⟩
  obtain ⟨a,ha⟩ := arms_of_simple (h6.simple hg h4) hr hi
  let t := (a 1).val
  have hf : r 1 ∈ star g t := (ha.incident 1 (a 1)).mpr rfl
  obtain ⟨W,D,_,ρ,J,hJ,p,x,H,hD,hu,_,hbal,_,_,htight⟩ :=
    balanced_obstruction (u := u) (r := r) (s := s) (T := {u}) hC (by simpa using h0)
      (fun _ : Empty => fun _ => 0) (b₀ := fun _ => 0) (fun _ => le_rfl) (by
        intro D hD hu _ _
        obtain ⟨q,hq,hq',z,hz,hz'⟩ := hD t
        simpa only [sum_of_isEmpty,zero_mul] using
          unpriced_comparison h4 hg hl h6 hr hi s (a 1).property
            (k := 0) (hr.ne (by decide)) hf (fun v _ => hD v)
            ⟨q,hq,hq',z,hz.1,hz'⟩ (hu _ (mem_singleton_self _)) 0)
      hw (by simpa only [sum_of_isEmpty,add_zero] using hb)
  exact ⟨W,D,ρ,J,hJ,p,x,H,hD,hu _ (mem_singleton_self _),by simpa using hbal,htight⟩

omit h4 hg hl h6 in
/-- An ordinary test at the same prices has to absorb the whole
gap through its extra charges. -/
theorem BalancedTest.extra {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {ρ : ℝ} {L : (E → Bool) → ℝ}
    (h : BalancedTest g u r s w (fun y => (∑ v, C v y) + L y) ρ p x H)
    (hp : RootedPrices g u) (hC : ∀ v, StarPrice (star g v) (C v))
    (hu : C u = fun _ => 0) :
    ∃ i y F, testRows g u r s i y F ∧ 3 * (6 * ρ - 1) ≤ ∑ j, L (y j) := by
  obtain ⟨i,y,F,ht,hc⟩ := test_of_reply hr hi (hp w h.prices.1 C hC hu) s
  have hm := h.excess ht
  rw [sum_add_distrib] at hm
  exact ⟨i,y,F,ht,by linarith only [hm,hc]⟩

/-- With ordinary star prices at all vertices, the comparison must
have positive price and exact separation at the optimum. -/
theorem comparison_balance (hp : RootedPrices g u) (ht : t ≠ u) (he : r k ≠ f)
    (hf : f ∈ star g t) (hw : ∀ d, 0 ≤ w d) (hC : ∀ v, StarPrice (star g v) (C v))
    (hu : C u = fun _ => 0) {γ : ℝ} (hγ : 0 ≤ γ)
    (hbad : ∀ i y F, testRows g u r s i y F →
      0 < ∑ j, (rowExcess w C (y j) (F j) + γ * (2 - 3 * diff (y j (r k)) (y j f)))) :
    ∃ (W : E → ℝ) (D : V → (E → Bool) → ℝ) (l ρ : ℝ)
      (J : Type) (_ : Fintype J) (p : J → ℝ) (x : J → E → Bool) (H : J → Finset E),
      (∀ v, StarPrice (star g v) (D v)) ∧ D u = (fun _ => 0) ∧
      0 < l ∧ 6 * ρ - 1 ≤ 2 * l ∧
      BalancedTest g u r s W (fun y => (∑ v, D v y) + l * (2 - 3 * diff (y (r k)) (y f)))
        ρ p x H ∧ TightStars g {u} D p x ∧ sep p x (r k) f = 2/3 := by
  letI : Nonempty E := ⟨f⟩
  let L (_ : Unit) (y : E → Bool) := 2 - 3 * diff (y (r k)) (y f)
  obtain ⟨W,D,l,ρ,J,hJ,p,x,H,hD,hD₀,hl',hb,_,heq,hstars⟩ :=
    balanced_obstruction (u := u) (r := r) (s := s) (T := {u}) hC (by simpa using hu)
      L (b₀ := fun _ => γ) (fun _ => hγ) (by
        intro D hD hD₀ l _
        obtain ⟨q,hq,hq',z,hz,hz'⟩ := hD t
        simpa [L] using unpriced_comparison h4 hg hl h6 hr hi s ht he hf
          (fun v _ => hD v) ⟨q,hq,hq',z,hz.1,hz'⟩ (hD₀ _ (mem_singleton_self _)) (l ()))
      hw (by simpa [L] using hbad)
  have h0 := hD₀ _ (mem_singleton_self _)
  simp [L] at hb
  obtain ⟨_,y,_,_,hpay⟩ := hb.extra hr hi hp hD h0
  have hbound (i) : l () * (2 - 3 * diff (y i (r k)) (y i f)) ≤ 2 * l () := by
    unfold diff
    split <;> linarith only [hl' ()]
  have hle := hpay.trans (sum_le_sum fun i _ => hbound i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hle
  have hpos : 0 < l () := by linarith only [hb.high,hle]
  refine ⟨W,D,l (),ρ,J,hJ,p,x,H,hD,h0,hpos,by linarith only [hle],hb,hstars,?_⟩
  have hsep : (∑ i, p i * (2 - 3 * diff (x i (r k)) (x i f))) = 0 := heq () hpos
  rw [comparison_mean hb.mass] at hsep
  linarith only [hsep]

#print axioms unpriced_comparison
#print axioms ordinary_balance
#print axioms comparison_balance

end
end RailBridge.Paired
