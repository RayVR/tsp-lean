import SignedCorners
import CycleMidpoint.Blocks
import UniformRank.Reflection

/-!
# Signed corner colorings and Tait colorings

Each Tait coloring gives a system of translation equations.
All its solutions give distinct corner colorings.
-/

namespace RailBridge.CubicSigns
open Finset Paired Binary Module
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {f : E → Tint} {b : E → 𝔽}
    {d : V → E → Tint} {t : V → Tint}

private def paint (g : E → V × V) (f : E → Tint) (t : V → Tint) (v : V) (e : E) : Tint :=
  if e ∈ star g v then t v + f e else 0

private def read (g : E → V × V) (d : V → E → Tint) (e : E) : Tint :=
  missing g d (g e).1 + d (g e).1 e

private theorem missing_paint (hf : Tait g f) (hd : ∀ v, (star g v).card = 3)
    (t : V → Tint) : missing g (paint g f t) = t := by
  funext v
  have he : ∑ e ∈ star g v, paint g f t v e = ∑ e ∈ star g v, (t v + f e) :=
    sum_congr rfl fun e he => by simp [paint,he]
  rw [missing, he,sum_add_distrib,sum_const,hf.sum hd,hd,add_zero]
  exact (show ∀ c : Tint, (3 : ℕ) • c = c by decide) _

private theorem paint_ok
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hd : ∀ v, (star g v).card = 3)
    (hf : Tait g f) (ht : signs g (fun e => normal (f e)) t = b) :
    Signed g b (paint g f t) := by
  refine ⟨fun v e he => if_neg he,?_,?_⟩
  · intro v i hi j hj he
    change i ∈ star g v at hi
    change j ∈ star g v at hj
    exact hf.2 v hi hj (by simpa [paint,hi,hj] using he)
  intro e
  obtain ⟨hu,hv⟩ := Turns.end_stars hg e
  rw [missing_paint hf hd]
  have h (v : V) (he : e ∈ star g v) : t v ≠ paint g f t v e := by
    simp [paint,he,hf.1 e]
  rw [fits_iff (h _ hu) (h _ hv)]
  simp only [paint,if_pos hu,if_pos hv,← add_assoc, CharTwo.add_self_eq_zero,zero_add]
  exact ⟨trivial,congrFun ht e⟩

private theorem read_paint
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hd : ∀ v, (star g v).card = 3)
    (hf : Tait g f) (t : V → Tint) : read g (paint g f t) = f := by
  funext e
  simp [read,missing_paint hf hd,paint,(Turns.end_stars hg e).1,← add_assoc,
    CharTwo.add_self_eq_zero]

private theorem decode
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hd : ∀ v, (star g v).card = 3)
    (h : Signed g b d) :
    Tait g (read g d) ∧ signs g (fun e => normal (read g d e)) (missing g d) = b ∧
      paint g (read g d) (missing g d) = d := by
  have he (e : E) := (fits_iff
    (unused h.2.1 hd _ (Turns.end_stars hg e).1)
    (unused h.2.1 hd _ (Turns.end_stars hg e).2) (b e)).mp (h.2.2 e)
  have hs (v : V) (e : E) (hv : e ∈ star g v) : read g d e = missing g d v + d v e := by
    rcases (CycleMidpoint.star_iff hg).mp hv with rfl|rfl
    · rfl
    exact (he e).1
  refine ⟨⟨?_,?_⟩,funext fun e => (he e).2,?_⟩
  · intro e hz
    have hn := unused h.2.1 hd _ (Turns.end_stars hg e).1
    exact hn (add_right_cancel (hz.trans (CharTwo.add_self_eq_zero _).symm))
  · intro v i hi j hj h'
    rw [hs v i hi,hs v j hj] at h'
    exact h.2.1 v hi hj (add_left_cancel h')
  funext v e
  by_cases hv : e ∈ star g v
  · simp [paint,hv,hs v e hv,← add_assoc,CharTwo.add_self_eq_zero]
  simp [paint,hv,h.1 v e hv]

/-- Signed corner colorings are in bijection with Tait colorings
together with all translations of the prescribed signs. -/
def cornerEquiv (hg : ∀ e, (g e).1 ≠ (g e).2) (hd : ∀ v, (star g v).card = 3)
    (b : E → 𝔽) :
    {d // Signed g b d} ≃
      Σ f : {f // Tait g f}, {t // signs g (fun e => normal (f.val e)) t = b} where
  toFun d := ⟨⟨read g d.val,(decode hg hd d.property).1⟩,
    missing g d.val,(decode hg hd d.property).2.1⟩
  invFun a := ⟨paint g a.1.val a.2.val,paint_ok hg hd a.1.property a.2.property⟩
  left_inv d := Subtype.ext (decode hg hd d.property).2.2
  right_inv a := by
    rcases a with ⟨⟨f,hf⟩,⟨t,ht⟩⟩
    apply Sigma.ext (Subtype.ext (read_paint hg hd hf t))
    apply (Subtype.heq_iff_coe_eq ?_).mpr
    · exact missing_paint hf hd t
    intro u
    simp [read_paint hg hd hf]

variable [Fintype V]

/-- The signs can be prescribed subject only to even parity and the existence
of a proper coloring by three edge colors. -/
theorem signed_iff
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hc : Connected g univ)
    (hd : ∀ v, (star g v).card = 3) (b : E → 𝔽) :
    (∃ d, Signed g b d) ↔ (∃ f, Tait g f) ∧ ∑ e, b e = 0 := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨hf,he,_⟩ := decode hg hd h
    rw [← he]
    exact ⟨⟨_,hf⟩,even (hf.flow hd) _⟩
  rintro ⟨⟨f,hf⟩,hb⟩
  obtain ⟨t,ht⟩ :=
    (signs_iff hg hc hd (fun e => normal_ne (hf.1 e)) (hf.flow hd) b).mpr hb
  exact ⟨_,paint_ok hg hd hf ht⟩

/-- For each even choice of signs, each Tait coloring gives
`2^(n/2 + 1)` corner colorings on a graph with `n` vertices. -/
theorem corner_count [Nonempty E]
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hc : Connected g univ)
    (hd : ∀ v, (star g v).card = 3) (hb : ∑ e, b e = 0) :
    Nat.card {d // Signed g b d} =
      Nat.card {f // Tait g f} * 2 ^ (Fintype.card V / 2 + 1) := by
  classical
  have hcard := incidence_total hg
  simp [hd] at hcard
  have he : Fintype.card V * finrank 𝔽 Tint + 1 - Fintype.card E =
      Fintype.card V / 2 + 1 := by
    simp only [Binary.Tint,finrank_prod,finrank_self]
    omega
  have h (f : {f // Tait g f}) :
      Nat.card {t // signs g (fun e => normal (f.val e)) t = b} =
        2 ^ (Fintype.card V / 2 + 1) := by
    rw [sign_count hg hc hd (fun e => normal_ne (f.property.1 e)) (f.property.flow hd) hb,he]
  rw [Nat.card_congr (cornerEquiv hg hd b), Nat.card_sigma]
  simp only [h,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

#print axioms cornerEquiv
#print axioms signed_iff
#print axioms corner_count
end
end RailBridge.CubicSigns
