import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

namespace CycleMidpoint

variable {V E : Type} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

/-- `labelCount` counts Boolean labels that are constant off `A`. -/
noncomputable def labelCount (g : E → V × V) (A : Finset E) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : V → Bool ↦
    ∀ e ∉ A, f (g e).1 = f (g e).2).card

/-- A constant label makes each label count positive. -/
theorem labelCount_pos (g : E → V × V) (A : Finset E) :
    0 < labelCount g A := by
  classical
  rw [labelCount, Finset.card_pos]
  refine ⟨fun _ ↦ false, ?_⟩
  simp

private lemma xor_right_cancel {a b h : Bool}
    (hab : Bool.xor a h = Bool.xor b h) : a = b := by
  cases a <;> cases b <;> cases h <;> simp_all

/-- A distinguishing label supplies a second copy of each smaller label. -/
theorem two_mul_labelCount_le
    (g : E → V × V) (X E0 : Finset E) (x y : V)
    (hmap : ∀ f : V → Bool,
      (∀ e ∉ X, f (g e).1 = f (g e).2) →
        (∀ e ∉ E0, f (g e).1 = f (g e).2) ∧ f x = f y)
    (hdist : ∃ h : V → Bool,
      (∀ e ∉ E0, h (g e).1 = h (g e).2) ∧ h x ≠ h y) :
    2 * labelCount g X ≤ labelCount g E0 := by
  classical
  let LX : Finset (V → Bool) := Finset.univ.filter fun f ↦
    ∀ e ∉ X, f (g e).1 = f (g e).2
  let L0 : Finset (V → Bool) := Finset.univ.filter fun f ↦
    ∀ e ∉ E0, f (g e).1 = f (g e).2
  obtain ⟨h, hh0, hxy⟩ := hdist
  let shift : (V → Bool) → V → Bool := fun f v ↦ Bool.xor (f v) (h v)
  have hshift0 : ∀ f ∈ LX, shift f ∈ L0 := by
    intro f hf
    have hfX : ∀ e ∉ X, f (g e).1 = f (g e).2 := by
      simpa [LX] using hf
    have hf0 := (hmap f hfX).1
    simp only [L0, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he
    simp only [shift]
    rw [hf0 e he, hh0 e he]
  have hplain0 : ∀ f ∈ LX, f ∈ L0 := by
    intro f hf
    have hfX : ∀ e ∉ X, f (g e).1 = f (g e).2 := by
      simpa [LX] using hf
    simpa [L0] using (hmap f hfX).1
  have hplainEq : ∀ f ∈ LX, f x = f y := by
    intro f hf
    have hfX : ∀ e ∉ X, f (g e).1 = f (g e).2 := by
      simpa [LX] using hf
    exact (hmap f hfX).2
  have hshiftNe : ∀ f ∈ LX, shift f x ≠ shift f y := by
    intro f hf
    have hfxy := hplainEq f hf
    simp only [shift]
    cases hfx : f x <;> cases hfy : f y <;>
      cases hhx : h x <;> cases hhy : h y <;> simp_all
  let embed : Bool × {f : V → Bool // f ∈ LX} →
      {f : V → Bool // f ∈ L0} := fun z ↦
    if z.1 then ⟨shift z.2.1, hshift0 z.2.1 z.2.2⟩
    else ⟨z.2.1, hplain0 z.2.1 z.2.2⟩
  have hinjective : Function.Injective embed := by
    rintro ⟨b, f⟩ ⟨c, k⟩ heq
    cases b <;> cases c
    · have hfk : f = k := by
        apply Subtype.ext
        simpa [embed] using congrArg Subtype.val heq
      subst k
      rfl
    · have hout := congrArg Subtype.val heq
      have hfk : f.1 x = shift k.1 x := congrFun hout x
      have hfk' : f.1 y = shift k.1 y := congrFun hout y
      exact ((hshiftNe k.1 k.2) ((hfk.symm.trans (hplainEq f.1 f.2)).trans hfk')).elim
    · have hout := congrArg Subtype.val heq
      have hfk : shift f.1 x = k.1 x := congrFun hout x
      have hfk' : shift f.1 y = k.1 y := congrFun hout y
      exact ((hshiftNe f.1 f.2) (hfk.trans ((hplainEq k.1 k.2).trans hfk'.symm))).elim
    · have hout : shift f.1 = shift k.1 := by
        simpa [embed] using congrArg Subtype.val heq
      have hfk : f = k := by
        apply Subtype.ext
        funext v
        have hv := congrFun hout v
        simp only [shift] at hv
        exact xor_right_cancel hv
      subst k
      rfl
  have hcard := Fintype.card_le_of_injective embed hinjective
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    Fintype.card_coe] at hcard
  simpa [labelCount, LX, L0] using hcard

#print axioms labelCount_pos
#print axioms two_mul_labelCount_le

end CycleMidpoint
