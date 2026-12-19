import RegularFactorPrice
import FactorDouble

/-!
# An even connection from cuts that keep a two-factor intact

Use a two-factor of low cost. All its edges are free for the connection step.
Only cuts with no edge of this factor affect the price of the connection.
-/

namespace RailBridge.Join

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A lower bound on cuts that contain no edge of some two-factor. -/
def FactorWidth (g : E → V × V) (d : ℕ) : Prop :=
  ∀ U : Finset E, (∀ q : V → ℕ, (∑ e ∈ U, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v) →
    ∀ f : V → Bool, PathSubtour.Nonconstant f → (∀ e ∈ U, f (g e).1 = f (g e).2) →
      d ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card

/-- Excess in the coefficient of the total cost, in units of `1/k`. -/
noncomputable def excess (k n d : ℕ) : ℝ :=
  2 * ((2 - 2 / (n : ℝ)) / d) * (k - 2 : ℝ)

theorem excess_nonneg {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) (d : ℕ) :
    0 ≤ excess k n d := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 ≤ 2 - 2 / (n:ℝ) := sub_nonneg.mpr
    ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have h0 : 0 ≤ (k:ℝ) - 2 := by linarith
  unfold excess
  positivity

private lemma factor_algebra {h n d : ℕ} (hh : 0 < h) (hd : 4 ≤ d)
    {u t w : ℝ} (hu : (h : ℝ) * u ≤ w)
    (ht : t ≤ (2 - 2 / (n : ℝ)) / d * (w - u)) :
    u + 2 * t ≤ (2 + excess (h+h) n d) / ((h+h : ℕ) : ℝ) * w := by
  let b := (2 - 2 / (n : ℝ)) / d
  have hb : 0 ≤ 1 - 2 * b := by
    have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have h : b ≤ 1 / 2 := (div_le_iff₀ (by linarith : (0 : ℝ) < d)).mpr (by
      linarith [show 0 ≤ 2 / (n : ℝ) by positivity])
    linarith
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have he : (2 + excess (h+h) n d) / ((h+h : ℕ) : ℝ) * w =
      (1 - 2 * b) * (w / h) + 2 * b * w := by
    rw [excess,Nat.cast_add]
    change (2 + 2 * b * ((h : ℝ) + h - 2)) / (h + h : ℝ) * w = _
    field_simp
    ring
  rw [he]
  change t ≤ b * (w-u) at ht
  have hud : u ≤ w / h := (le_div_iff₀ hh').mpr (by rwa [mul_comm])
  have hw := mul_le_mul_of_nonneg_left hud hb
  linarith only [hw,ht]

theorem FactorWidth.connection {g : E → V × V} {d h : ℕ} [Nonempty V]
    (hwidth : FactorWidth g d) (hd : 4 ≤ d) (hh : 0 < h)
    (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hreg : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = (h+h) * ∑ v, q v)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      h+h ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ T : Finset (E × Fin 3), Connected (fun z => g z.1) T ∧
      (∀ f : V → Bool, Even (T.filter fun z => f (g z.1).1 ≠ f (g z.1).2).card) ∧
      (∑ z ∈ T, w z.1) ≤
        (2 + excess (h+h) (Fintype.card V) d) / ((h+h : ℕ) : ℝ) * ∑ e, w e := by
  have hb (f) (hf : PathSubtour.Nonconstant f) : h+h ≤ boundary g f := by
    simpa only [boundary,jump,card_filter,ite_not] using hc f hf
  obtain ⟨U,hu,hcost⟩ := factor_price hh hg hreg hb w
  let c := fun e => if e ∈ U then 0 else w e
  have hn (e) : 0 ≤ c e := by unfold c; split; exact le_rfl; exact hw e
  obtain ⟨F,hF,hprice⟩ := cheap_connection g d (by omega) U (hwidth U hu) c hn
  have hconn : Connected g (U ∪ (F \ U)) := by simpa [union_sdiff_self_eq_union] using hF
  obtain ⟨T,hT,he,hweight⟩ := double_factor g U (F \ U) hu hconn
  refine ⟨T,hT,he,?_⟩
  rw [hweight]
  apply factor_algebra hh hd hcost
  rw [← sum_add_sum_compl U w,add_sub_cancel_left]
  simpa only [c,compl_eq_univ_sdiff,sdiff_eq_filter,sum_filter,ite_not] using hprice

#print axioms FactorWidth.connection

end RailBridge.Join
