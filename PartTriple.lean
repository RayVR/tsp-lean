import PartDimension
import BridgeExchange

/-!
# Component counts for three edge sets

Each of the three sets has even components. The union is connected.
For each pair, a label map is constant on the edges of that pair.
The parity of the parts limits the sum of the three label counts.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

variable {V E I α β γ : Type} {g : E → V × V} {A B C : Finset E}

/-- The map has the same value at the two ends of each edge of A. -/
def Flat (g : E → V × V) (A : Finset E) (f : V → α) : Prop :=
  ∀ e ∈ A, f (g e).1 = f (g e).2

theorem Flat.comp {f : V → α} (h : Flat g A f) (k : α → β) : Flat g A (k ∘ f) :=
  fun e he => congrArg k (h e he)

private theorem flat_constant {f : V → ZMod 2} (hc : Connected g A) (hf : Flat g A f)
    (u v : V) : f u = f v := by
  have h := hc (fun i => decide (f i = f v)) (by
    intro e he
    dsimp only
    rw [hf e he]) u v
  simpa using h

variable [DecidableEq E]

private theorem relations (hc : Connected g (A ∪ B ∪ C))
    {f h k : V → ZMod 2} (hf : Flat g (B ∪ C) f) (hh : Flat g (A ∪ C) h)
    (hk : Flat g (A ∪ B) k) (he : ∀ v, f v + h v + k v = 0) :
    (∀ u v, f u = f v) ∧ (∀ u v, h u = h v) := by
  constructor
  · apply flat_constant hc
    intro e hmem
    by_cases ha : e ∈ A
    · have eq := (he (g e).1).trans (he (g e).2).symm
      rw [hh e (mem_union_left _ ha),hk e (mem_union_left _ ha)] at eq
      exact add_right_cancel (add_right_cancel eq)
    · exact hf e (by simpa [ha] using hmem)
  · apply flat_constant hc
    intro e hmem
    by_cases hb : e ∈ B
    · have eq := (he (g e).1).trans (he (g e).2).symm
      rw [hf e (mem_union_left _ hb),hk e (mem_union_right _ hb)] at eq
      exact add_left_cancel (add_right_cancel eq)
    · exact hh e (by simpa [hb] using hmem)

variable [Fintype V]

/-- Each component has an even number of vertices. -/
def EvenParts (g : E → V × V) (A : Finset E) : Prop :=
  ∀ f : V → ZMod 2, Flat g A f → ∑ v, f v = 0

private theorem dot_zero (ha : EvenParts g A) (hb : EvenParts g B) (hc : EvenParts g C)
    {f f' h h' k k' : V → ZMod 2}
    (hf : Flat g (B ∪ C) f) (hf' : Flat g (B ∪ C) f')
    (hh : Flat g (A ∪ C) h) (hh' : Flat g (A ∪ C) h')
    (hk : Flat g (A ∪ B) k) (hk' : Flat g (A ∪ B) k') :
    ∑ v, (f v + h v + k v) * (f' v + h' v + k' v) = 0 := by
  have hp {X Y Z : Finset E} (hx : EvenParts g X) {a b : V → ZMod 2}
      (h₁ : Flat g Y a) (h₂ : Flat g Z b) (hy : X ⊆ Y) (hz : X ⊆ Z) :
      ∑ v, a v * b v = 0 := by
    apply hx
    intro e he
    dsimp only
    rw [h₁ e (hy he),h₂ e (hz he)]
  simp only [add_mul,mul_add,sum_add_distrib]
  rw [hp hb hf hf' subset_union_left subset_union_left,
    hp hc hf hh' subset_union_right subset_union_right,
    hp hb hf hk' subset_union_left subset_union_right,
    hp hc hh hf' subset_union_right subset_union_right,
    hp ha hh hh' subset_union_left subset_union_left,
    hp ha hh hk' subset_union_left subset_union_left,
    hp hb hk hf' subset_union_right subset_union_left,
    hp ha hk hh' subset_union_left subset_union_left,
    hp ha hk hk' subset_union_left subset_union_left]
  simp

variable [Fintype I] [DecidableEq I]

def evenCount (l : V → I) : ℕ :=
  (univ.filter fun i => Even (univ.filter fun v => l v = i).card).card

/-- Each odd part contributes one unit. Each even part contributes two units.
A subspace on even parts gives a deduction for its dimension outside the label image. -/
theorem triple [Fintype α] [Fintype β] [Fintype γ]
    (u : V) (l : V → I) (hl : Function.Surjective l)
    (hA : EvenParts g A) (hB : EvenParts g B) (hC : EvenParts g C)
    (hconn : Connected g (A ∪ B ∪ C))
    (a : I → α) (b : I → β) (c : I → γ)
    (ha : Function.Surjective a) (hb : Function.Surjective b) (hc : Function.Surjective c)
    (fa : Flat g (B ∪ C) (a ∘ l)) (fb : Flat g (A ∪ C) (b ∘ l))
    (fc : Flat g (A ∪ B) (c ∘ l))
    (R : Submodule (ZMod 2) (I → ZMod 2))
    (hR : ∀ x ∈ R, ∀ i, ¬ Even (univ.filter fun v => l v = i).card → x i = 0) :
    2 * (Fintype.card α + Fintype.card β + Fintype.card γ + finrank (ZMod 2) R) ≤
      Fintype.card I + evenCount l + 4 +
        2 * finrank (ZMod 2) (LinearMap.range (labels a b c) ⊓ R : Submodule _ _) := by
  let z (i : I) : ZMod 2 := (univ.filter fun v => l v = i).card
  have hz (i : I) : z i = 0 ↔ Even (univ.filter fun v => l v = i).card := by
    rw [even_iff_two_dvd]
    exact ZMod.natCast_zmod_eq_zero_iff_dvd _ _
  have hs (F : I → ZMod 2) : (∑ i, z i * F i) = ∑ v, F (l v) := by
    rw [← sum_fiberwise univ l (fun v => F (l v))]
    apply sum_congr rfl
    intro i _
    rw [show z i * F i = ∑ _ ∈ univ.filter (fun v => l v = i), F i by
      simp [z,nsmul_eq_mul]]
    exact sum_congr rfl fun v hv => congrArg F (mem_filter.mp hv).2.symm
  unfold evenCount
  simp_rw [← hz]
  refine label_bound (l u) z a b c ha hb hc ?_ ?_ R
    (fun x hx i hi => hR x hx i (fun hh => hi ((hz i).mpr hh)))
  · intro f p q h
    have hh := relations hconn (fa.comp f) (fb.comp p) (fc.comp q) (fun v => h (l v))
    constructor
    · intro i j
      obtain ⟨v,rfl⟩ := hl i
      obtain ⟨w,rfl⟩ := hl j
      exact hh.1 v w
    · intro i j
      obtain ⟨v,rfl⟩ := hl i
      obtain ⟨w,rfl⟩ := hl j
      exact hh.2 v w
  · intro f f' p p' q q'
    exact (hs (fun i => (f (a i) + p (b i) + q (c i)) *
      (f' (a i) + p' (b i) + q' (c i)))).trans
      (dot_zero hA hB hC (fa.comp f) (fa.comp f') (fb.comp p) (fb.comp p')
        (fc.comp q) (fc.comp q'))

#print axioms triple
end
end RailBridge.PairRank
