import EulerBasis
import ParityCharacter

/-!
# One parity join for each class and one for all vertices

An edge used an odd number of times costs one copy.
An edge used a positive even number of times costs two copies.
No condition connects the union of the joins.
-/

namespace RailBridge.SharedJoins
open Finset Binary
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E K : Type} [Fintype E] {g : E → V × V}

/-- A binary edge set with odd vertices exactly T. -/
def HasOdd (g : E → V × V) (T : Finset V) (a : E → 𝔽) : Prop :=
  ∀ f, (∑ e, a e * diff g f e) = ∑ v ∈ T, f v

/-- Check the odd vertices one star at a time. -/
theorem hasOdd_iff [Fintype V] [DecidableEq V] {T : Finset V} {a : E → 𝔽} :
    HasOdd g T a ↔ ∀ v, (∑ e ∈ Paired.star g v, a e) = if v ∈ T then 1 else 0 := by
  constructor
  · intro h v
    rw [← star_value,h]
    simp
  intro h f
  rw [← star_boundary]
  simp [h,ite_mul,← sum_filter]

/-- Symmetric difference with all the class joins. -/
def toggle [Fintype K] (a : E → 𝔽) (J : K → E → 𝔽) (e : E) : 𝔽 :=
  a e + ∑ i, J i e

/-- Charge the parity of the number of uses. Keep two copies for a positive even count. -/
def load [Fintype K] (a : E → 𝔽) (J : K → E → 𝔽) (e : E) : ℕ :=
  if toggle a J e = 0 then (if ∀ i, J i e = 0 then 0 else 2) else 1

variable [Fintype K] {J : K → E → 𝔽} {a : E → 𝔽}

omit [Fintype E] in
theorem load_zero (e : E) : load a J e = 0 ↔ a e = 0 ∧ ∀ i, J i e = 0 := by
  by_cases h : ∀ i, J i e = 0
  · simp [load,toggle,h]
  by_cases ht : toggle a J e = 0 <;> simp [load,h,ht]

omit [Fintype E] in
theorem load_parity (e : E) : (load a J e : 𝔽) = toggle a J e := by
  unfold load
  split
  next h => split <;> rw [h] <;> decide
  next h =>
    exact (show ∀ b : 𝔽, b ≠ 0 → (↑(1 : ℕ) : 𝔽) = b by decide) _ h

omit [Fintype E] in
theorem toggle_twice (a : E → 𝔽) (J : K → E → 𝔽) : toggle (toggle a J) J = a := by
  funext e
  rw [toggle,toggle,add_assoc,CharTwo.add_self_eq_zero,add_zero]

variable [Fintype V] [DecidableEq K] {L : V → K}

/-- The combined parity vanishes at each vertex if and only if the last join
has all vertices as terminals. -/
theorem toggle_flow (hJ : ∀ i, HasOdd g (univ.filter fun v => L v = i) (J i)) :
    Binary.Flow g (toggle a J) ↔ HasOdd g univ a := by
  have h (f : V → 𝔽) :
      (∑ e, toggle a J e * diff g f e) = (∑ e, a e * diff g f e) + ∑ v, f v := by
    simp only [toggle,add_mul,sum_mul,sum_add_distrib]
    congr 1
    rw [sum_comm]
    simp_rw [fun i => hJ i f,sum_filter]
    rw [sum_comm]
    simp
  simp only [Binary.Flow,HasOdd,h,← CharTwo.sub_eq_add,sub_eq_zero]

/-- A solution of the joint price test. -/
def Within (g : E → V × V) (L : V → K) (w : E → ℝ) (B : ℝ) : Prop :=
  ∃ (a : E → 𝔽) (J : K → E → 𝔽), HasOdd g univ a ∧
    (∀ i, HasOdd g (univ.filter fun v => L v = i) (J i)) ∧
    (∑ e, (load a J e : ℝ) * w e) ≤ B

#print axioms hasOdd_iff
#print axioms toggle_flow

variable [DecidableEq E] {T : Finset V} {S : Finset E}

omit [Fintype K] [DecidableEq K] in
/-- A join inside a prescribed edge set follows from a test on its component space. -/
theorem join_inside (hT : ∀ f, (∀ e ∈ S, diff g f e = 0) → ∑ v ∈ T, f v = 0) :
    ∃ y : E → 𝔽, (∀ e ∉ S, y e = 0) ∧ HasOdd g T y := by
  classical
  let b (v) : 𝔽 := if v ∈ T then 1 else 0
  have hb (f : V → 𝔽) : (∑ v, b v * f v) = ∑ v ∈ T, f v := by
    simp [b,ite_mul,← sum_filter]
  have hz (f : V → 𝔽) (hf : ∀ e ∈ univ \ Sᶜ, diff g f e = 0) :
      ∑ v, b v * f v = 0 := by
    rw [hb]
    exact hT f (fun e he => hf e (by simp [he]))
  obtain ⟨y,hy,he⟩ := Uniform.marked_boundary (g := g) Sᶜ b hz
  exact ⟨y,fun e h => hy e (mem_compl.mpr h),fun f => (he f).trans (hb f)⟩

/-- Even edges and a second set of doubled edges can pay for all the joins at once. -/
theorem within_of_space {s F : Finset E} (hs : EvenState g s)
    (hL : ∀ i f, (∀ e ∈ s ∪ F, diff g f e = 0) →
      (∑ v ∈ univ.filter (fun u => L u = i), f v) = 0)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {B : ℝ}
    (hcost : (∑ e ∈ s, w e) + 2 * ∑ e ∈ F, w e ≤ B) :
    Within g L w B := by
  choose J hJ ho using fun i => join_inside (hL i)
  let p (e) : 𝔽 := if e ∈ s then 1 else 0
  have hp : Binary.Flow g p := by
    intro f
    simp only [p,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
      diff,CharTwo.sub_eq_add]
    exact hs f
  refine ⟨toggle p J,J,(toggle_flow ho).mp (by rwa [toggle_twice]),ho,le_trans ?_ hcost⟩
  rw [← univ_inter s,← univ_inter F,← filter_mem_eq_inter,← filter_mem_eq_inter,
    sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases he : e ∈ s
  · simp [load,toggle_twice,p,he]
    split <;> linarith [hw e]
  by_cases hf : e ∈ F
  · simp [load,toggle_twice,p,he,hf]
    split <;> linarith [hw e]
  have hz : ∀ i, J i e = 0 := fun i => hJ i e (by simp [he,hf])
  simp [load,toggle_twice,p,he,hf,hz]


/-- Compression recovers the component constraint and preserves the price. -/
theorem Within.space {w : E → ℝ} {B : ℝ} (h : Within g L w B) :
    ∃ s F : Finset E, EvenState g s ∧
      (∀ i f, (∀ e ∈ s ∪ F, diff g f e = 0) →
        (∑ v ∈ univ.filter (fun u => L u = i), f v) = 0) ∧
      (∑ e ∈ s, w e) + 2 * ∑ e ∈ F, w e ≤ B := by
  obtain ⟨a,J,ha,hj,hc⟩ := h
  let s := univ.filter fun e => toggle a J e ≠ 0
  let F := univ.filter fun e => load a J e = 2
  refine ⟨s,F,?_,?_,le_trans (le_of_eq ?_) hc⟩
  · intro f
    have he := (toggle_flow hj).mpr ha f
    rw [← he,sum_filter]
    apply sum_congr rfl
    intro e _
    rw [diff,CharTwo.sub_eq_add]
    generalize toggle a J e = b
    fin_cases b <;> simp
  · intro i f hf
    rw [← hj]
    apply sum_eq_zero
    intro e _
    by_cases he : J i e = 0
    · rw [he,zero_mul]
    have hne : ¬ ∀ j, J j e = 0 := fun h => he (h i)
    have hem : e ∈ s ∪ F := by
      by_cases ht : toggle a J e = 0 <;> simp [s,F,load,ht,hne]
    rw [hf e hem,mul_zero]
  · unfold s F
    rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    unfold load
    split_ifs <;> first | contradiction | norm_num

/-- No surcharge is necessary for any prescribed partition into even classes. -/
theorem within_of_tour [DecidableEq V] (r : V) (hall : Connected g univ)
    {b : E → ℝ} (hb : ∀ e, 0 ≤ b e) (ht : TourBudget g r b)
    (hL : ∀ i, Even (univ.filter fun v => L v = i).card)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Within g L w (∑ e, b e * w e) := by
  obtain ⟨s,F,hs,hc,hcost⟩ := priced_parity r hall hb ht w hw
  apply within_of_space hs _ hw hcost
  intro i f hf
  have h := Turns.label_const hc f (fun e he => sub_eq_zero.mp (hf e he))
  rw [sum_congr rfl (fun v _ => h v r),sum_const,nsmul_eq_mul,
    ZMod.eq_zero_iff_even.mpr (hL i),zero_mul]

#print axioms within_of_space
#print axioms Within.space
#print axioms within_of_tour

end
end RailBridge.SharedJoins
