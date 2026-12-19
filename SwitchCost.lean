import SwitchCut

/-!
# From links between circuits to one circuit

A link between two different circuits permits a change of pairs at the site.
If all cuts agree there, no change is necessary.
-/

namespace CircuitSwitch

open Finset RailBridge
open scoped Classical

variable {I R V : Type} {r : I → Fin 4 → V} {e : R → V × V}

def Joined (r : I → Fin 4 → V) (e : R → V × V) (b : I → Bool) : Prop :=
  ∀ f, Honors r e b f → ∀ u v, f u = f v

variable [Fintype I]

/-- Each cut with two colors and even counts splits three or more sites. -/
def ThreeSites (r : I → Fin 4 → V) (e : R → V × V) : Prop :=
  ∀ f, Fixed e f → PathSubtour.Nonconstant f → (∀ i, Even (ones (f ∘ r i))) →
    3 ≤ (univ.filter fun i => ¬Flat (f ∘ r i)).card

theorem Balanced.merge (h : Balanced r e) (T : Finset I) (b : I → Bool)
    (hc : ∀ f, Honors r e b f → (∀ i ∈ T, Flat (f ∘ r i)) → ∀ u v, f u = f v) :
    ∃ d, Joined r e d ∧ ∀ i ∉ T, d i = b i := by
  induction T using Finset.induction_on generalizing b with
  | empty =>
    exact ⟨b,fun f hf => hc f hf (by simp), fun _ _ => rfl⟩
  | @insert i T _ ih =>
    by_cases hs : ∀ f, Honors r e b f → Flat (f ∘ r i)
    · obtain ⟨d,hd,ho⟩ := ih b fun f hf hT => hc f hf (by simpa [hs f hf] using hT)
      exact ⟨d,hd,fun j hj => ho j (fun h' => hj (mem_insert_of_mem h'))⟩
    push_neg at hs
    obtain ⟨g,hg,hn⟩ := hs
    obtain ⟨d,hd,ho⟩ := ih (Function.update b i (!b i)) fun f hf hT => by
      obtain ⟨hf',hi⟩ := h.change hg hn hf
      exact hc f hf' (by simpa [hi] using hT)
    refine ⟨d,hd,fun j hj => ?_⟩
    simp only [mem_insert,not_or] at hj
    rw [ho j hj.2,Function.update_of_ne hj.1]

/-- Indices for the fixed links, the two pairs at each site and a possible connection. -/
abbrev Links (R I : Type) := R ⊕ (I × Bool) ⊕ I

def ends (r : I → Fin 4 → V) (e : R → V × V) (b : I → Bool) : Links R I → V × V
  | .inl k => e k
  | .inr (.inl (i,false)) => (r i 0,if b i then r i 1 else r i 3)
  | .inr (.inl (i,true)) => (r i 2,if b i then r i 3 else r i 1)
  | .inr (.inr i) => (r i 0,r i 2)

variable [Fintype R]

noncomputable def base (R I : Type) [Fintype R] [Fintype I] : Finset (Links R I) :=
  univ.filter fun z => ∀ i : I, z ≠ .inr (.inr i)

theorem honors_iff {b : I → Bool} {f : V → Bool} :
    Honors r e b f ↔ ∀ z ∈ base R I, f (ends r e b z).1 = f (ends r e b z).2 := by
  constructor
  · rintro ⟨hf,hp⟩ (k | (⟨i,j⟩ | i)) hz
    · exact hf k
    · have hu := hp i
      cases j <;> cases h : b i <;> simp [Pairs,h,ends] at hu ⊢ <;> aesop
    · simp [base] at hz
  · intro h
    refine ⟨fun k => h (.inl k) (by simp [base]),fun i => ?_⟩
    have h₀ := h (.inr (.inl (i,false))) (by simp [base])
    have h₁ := h (.inr (.inl (i,true))) (by simp [base])
    cases h : b i <;> simp [ends,h,Pairs] at h₀ h₁ ⊢ <;> aesop

theorem Pairs.flat_iff {b : Bool} {x : Fin 4 → Bool} (h : Pairs b x) :
    Flat x ↔ x 0 = x 2 := by
  cases b <;> simp [Pairs,Flat] at h ⊢ <;> aesop

theorem ThreeSites.card (h : ThreeSites r e) (b : I → Bool) (f : V → Bool)
    (hne : ∃ u v, f u ≠ f v)
    (hc : ∀ z ∈ base R I, f (ends r e b z).1 = f (ends r e b z).2) :
    3 ≤ (univ.filter fun z => f (ends r e b z).1 ≠ f (ends r e b z).2).card := by
  have hf := honors_iff.mpr hc
  refine (h f hf.1 hne (fun i => (hf.2 i).even)).trans ?_
  apply card_le_card_of_injOn (fun i => .inr (.inr i))
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hi).2 ((hf.2 i).flat_iff.mpr he)⟩
  · intro i _ j _ hij
    exact Sum.inr.inj (Sum.inr.inj hij)

#print axioms Balanced.merge
#print axioms honors_iff
#print axioms ThreeSites.card

end CircuitSwitch

/-!
## The price of a single circuit

Start with the cheaper choice at each site.
Each cut has three or more links.
The connection costs at most two thirds of the sum of the absolute price differences.
-/

namespace CircuitSwitch

open Finset RailBridge
open scoped Classical

noncomputable section

def charge (h t : ℝ) : ℝ :=
  min h t + 2 / 3 * |h - t|

variable {I R V : Type} [Fintype I] [Fintype R] [Fintype V] [Nonempty V]
    {r : I → Fin 4 → V} {e : R → V × V}

private def linkCost (R : Type) (w : I → ℝ) : Links R I → ℝ
  | .inr (.inr i) => w i
  | _ => 0

private theorem connection (h : Balanced r e) (hs : ThreeSites r e)
    (b : I → Bool) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ T : Finset I, (∃ d, Joined r e d ∧ ∀ i ∉ T, d i = b i) ∧
      (∑ i ∈ T, w i) ≤ 2 / 3 * ∑ i, w i := by
  have hnn : ∀ z, 0 ≤ linkCost R w z := by
    rintro (k | (j | i))
    · exact le_rfl
    · exact le_rfl
    exact hw i
  obtain ⟨F,hF,hc⟩ := cheap_connection (ends r e b) 3 (by decide) (base R I)
    (hs.card b) (linkCost R w) hnn
  let T := univ.filter fun i => (.inr (.inr i) : Links R I) ∈ F
  refine ⟨T,h.merge T b ?_,?_⟩
  · intro f hf ht
    apply hF f
    rintro z hz
    rcases mem_union.mp hz with hz | hz
    · exact honors_iff.mp hf z hz
    rcases z with k | (j | i)
    · exact hf.1 k
    · exact honors_iff.mp hf _ (by simp [base])
    exact (ht i (mem_filter.mpr ⟨mem_univ i,hz⟩)).2.1
  · have heq : (∑ z ∈ F, linkCost R w z) = ∑ i ∈ T, w i := by
      calc
        _ = ∑ z, if z ∈ F then linkCost R w z else 0 := by rw [← sum_filter]; simp
        _ = _ := by
          simp only [Links,Fintype.sum_sum_type,linkCost,ite_self,sum_const_zero,zero_add]
          rw [← sum_filter]
    have hall : (∑ z, linkCost R w z) = ∑ i, w i := by
      simp [Links,Fintype.sum_sum_type,linkCost]
    rw [heq,hall,Nat.cast_ofNat] at hc
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => hw i))
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num)

private def best (p : Bool → ℝ) : Bool := decide (p true ≤ p false)

private lemma best_cost (p : Bool → ℝ) (d : Bool) :
    p d ≤ min (p false) (p true) + (if d = best p then 0 else |p false - p true|) := by
  rcases le_or_gt (p true) (p false) with h | h
  · cases d <;> simp [best,h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  · cases d <;> simp [best,not_le.mpr h,min_eq_left h.le,abs_of_nonpos (sub_nonpos.mpr h.le)]

/-- The sum of the local charges covers the price of a single circuit. -/
theorem circuit_cost (h : Balanced r e) (hs : ThreeSites r e) (p : I → Bool → ℝ) :
    ∃ d, Joined r e d ∧ (∑ i, p i (d i)) ≤ ∑ i, charge (p i false) (p i true) := by
  let w := fun i => |p i false - p i true|
  obtain ⟨T,⟨d,hd,ho⟩,ht⟩ := connection h hs (fun i => best (p i)) w (fun _ => abs_nonneg _)
  refine ⟨d,hd,?_⟩
  calc
    _ ≤ ∑ i, (min (p i false) (p i true) + if i ∈ T then w i else 0) := by
      refine sum_le_sum fun i _ => (best_cost _ _).trans (add_le_add le_rfl ?_)
      by_cases hi : i ∈ T
      · rw [if_pos hi]
        split
        · exact abs_nonneg _
        · exact le_rfl
      simp [ho i hi,hi]
    _ = (∑ i, min (p i false) (p i true)) + ∑ i ∈ T, w i := by
      rw [sum_add_distrib,← sum_filter]
      simp
    _ ≤ _ := by
      simp only [charge,sum_add_distrib,← mul_sum]
      exact add_le_add le_rfl ht

#print axioms circuit_cost

end
end CircuitSwitch
