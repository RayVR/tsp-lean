import StarPrices
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Two pair prices at a vertex

One term gives a lower limit on a separation rate.
The second gives an upper limit on a second separation rate.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

/-- The color of port zero differs from the color of port j. -/
def stateDiff (s j : Fin 4) : ℝ := if s = 0 ∨ s = j then 0 else 1

theorem PriceBound.rays {z : Fin 4 → ℝ} (hz : PriceBound z) :
    ∃ i k : Fin 4, i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (∀ M, 0 ≤ M → (∀ s, z s ≤ M) → 2 * a ≤ M) ∧
      ∀ s, z s ≤ a * (2 - 3 * stateDiff s i) + b * (3 * stateDiff s k - 2) := by
  let Z := fun j : Fin 3 => z j.succ
  let σ := Tuple.sort Z
  let i := (σ 2).succ
  let j := (σ 1).succ
  let k := (σ 0).succ
  have hij : i ≠ j := Fin.succ_injective _ |>.ne (σ.injective.ne (by decide))
  have hik : i ≠ k := Fin.succ_injective _ |>.ne (σ.injective.ne (by decide))
  have hjk : j ≠ k := Fin.succ_injective _ |>.ne (σ.injective.ne (by decide))
  have hz1 : i ≠ 0 := Fin.succ_ne_zero _
  have hz2 : j ≠ 0 := Fin.succ_ne_zero _
  have hz3 : k ≠ 0 := Fin.succ_ne_zero _
  have ho : z k ≤ z j := Tuple.monotone_sort Z (show (0 : Fin 3) ≤ 1 by decide)
  have ho' : z j ≤ z i := Tuple.monotone_sort Z (show (1 : Fin 3) ≤ 2 by decide)
  have ht : z k + z j + z i ≤ 0 := by
    have he := Equiv.sum_comp σ Z
    rw [Fin.sum_univ_three,Fin.sum_univ_three] at he
    exact he.le.trans hz.1
  have hm : z 0 + 2 * z j ≤ 0 := by
    rcases hz.2 i j hz1 hz2 hij with h|h <;> linarith
  have hex : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (∀ M, 0 ≤ M → (∀ s, z s ≤ M) → 2 * a ≤ M) ∧
      z 0 ≤ 2*a-2*b ∧ z i ≤ 2*a+b ∧ z j ≤ b-a ∧ z k ≤ -a-2*b := by
    by_cases h : 0 ≤ z i + 2*z j
    · refine ⟨(z i-z j)/3,(z i+2*z j)/3,by linarith,by linarith,?_,by linarith,
        by linarith,by linarith,by linarith⟩
      exact fun M _ hM => by linarith [hM i]
    let m := max 0 (max (z 0) (z i))
    have h₁ : 0 ≤ m := le_max_left _ _
    have h₂ : z 0 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have h₃ : z i ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have h₄ : m ≤ -2*z j := max_le (by linarith) (max_le (by linarith) (by linarith))
    refine ⟨m/2,0,by linarith,le_rfl,?_,by linarith,by linarith,by linarith,by linarith⟩
    intro M hM hz
    linarith only [show m ≤ M from max_le hM (max_le (hz 0) (hz i))]
  obtain ⟨a,b,ha,hb,hM,h0,h1,h2,h3⟩ := hex
  refine ⟨i,k,hz1,hz3,hik,a,b,ha,hb,hM,?_⟩
  intro s
  have hall : ∀ s : Fin 4, s = 0 ∨ s = i ∨ s = j ∨ s = k := by
    intro t
    refine Fin.cases (Or.inl rfl) (fun a => ?_) t
    obtain ⟨l,rfl⟩ := σ.surjective a
    fin_cases l
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inl rfl)
  rcases hall s with rfl|rfl|rfl|rfl <;>
    simp [stateDiff,hz1,hz2,hz3,hik,hjk,Ne.symm hij,Ne.symm hik] <;> linarith

#print axioms PriceBound.rays

theorem stateDiff.read (x : Fin 4 → Bool) (h : Even (∑ i, (x i).toNat))
    (i : Fin 4) (hi : i ≠ 0) :
    stateDiff (cutState x) i = diff (x 0) (x i) := by
  revert hi
  refine Fin.cases ?_ (fun j _ => ?_) i
  · simp
  simp only [stateDiff,diff,state_same x h j]

variable {E : Type} [DecidableEq E]

/-- A price has one penalty for low separation and one for high separation. -/
theorem StarPrice.pair_charge {S : Finset E} {C : (E → Bool) → ℝ} (hC : StarPrice S C) :
    ∃ d e f, d ∈ S ∧ e ∈ S ∧ f ∈ S ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (∀ M, 0 ≤ M → (∀ x, C x ≤ M) → 2 * a ≤ M) ∧
      ∀ {I : Type} [Fintype I] (p : I → ℝ) (x : I → E → Bool),
        (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
        (∀ i, Even (∑ a ∈ S, (x i a).toNat)) →
        (∑ i, p i * C (x i)) ≤ a * (2 - 3 * sep p x d e) + b * (3 * sep p x d f - 2) := by
  obtain ⟨r,hr,hr',z,hz,he⟩ := hC
  obtain ⟨i,k,hi,hk,hik,a,b,ha,hb,hM,h⟩ := hz.rays
  have hm (t) : r t ∈ S := by rw [← hr']; exact mem_image_of_mem _ (mem_univ _)
  refine ⟨r 0,r i,r k,hm _,hm _,hm _,hr.ne (Ne.symm hi),hr.ne (Ne.symm hk),hr.ne hik,
    a,b,ha,hb,?_,?_⟩
  · intro M hp hc
    apply hM M hp
    intro s
    let x := pattern s ∘ Function.invFun r
    have ht : x ∘ r = pattern s :=
      funext fun j => congrArg (pattern s) (Function.leftInverse_invFun hr j)
    simpa only [he,ht,pattern_state] using hc x
  intro I _ p x hp ht hx
  have hu (j) : p j * C (x j) ≤
      a * (2 * p j - 3 * (p j * diff (x j (r 0)) (x j (r i)))) +
      b * (3 * (p j * diff (x j (r 0)) (x j (r k))) - 2 * p j) := by
    have hv := hx j
    rw [← hr',sum_image hr.injOn] at hv
    rw [he]
    apply (mul_le_mul_of_nonneg_left (h _) (hp j)).trans_eq
    rw [stateDiff.read (x j ∘ r) hv i hi,stateDiff.read (x j ∘ r) hv k hk]
    simp only [Function.comp_apply]
    ring
  have hm' := sum_le_sum (s := univ) fun j _ => hu j
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,ht,mul_one] at hm'
  exact hm'

#print axioms StarPrice.pair_charge

/-- Only two of the three separation rates enter the price test.
One has a lower bound and the other has an upper bound. -/
theorem StarPrice.pairs {S : Finset E} {C : (E → Bool) → ℝ} (hC : StarPrice S C) :
    ∃ d e f, d ∈ S ∧ e ∈ S ∧ f ∈ S ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
      ∀ {I : Type} [Fintype I] (p : I → ℝ) (x : I → E → Bool),
        (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
        (∀ i, Even (∑ a ∈ S, (x i a).toNat)) →
        2/3 ≤ sep p x d e → sep p x d f ≤ 2/3 → (∑ i, p i * C (x i)) ≤ 0 := by
  obtain ⟨d,e,f,hd,he,hf,hde,hdf,hef,a,b,ha,hb,_,h⟩ := hC.pair_charge
  refine ⟨d,e,f,hd,he,hf,hde,hdf,hef,?_⟩
  intro I _ p x hp ht hx hlo hhi
  exact (h p x hp ht hx).trans (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos ha (by linarith only [hlo]))
    (mul_nonpos_of_nonneg_of_nonpos hb (by linarith only [hhi])))

#print axioms StarPrice.pairs
end
end RailBridge.Paired

/-!
# Root distributions for the two price inequalities

For the split states, use equal weights.
For each pair of split states, give one third to state zero.
The proportions for these two states can vary.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

def rootShare (i j : Fin 4) (a b : ℝ) (k : Fin 4) : ℝ :=
  (if k = 0 then 1/3 else 0) + (if k = i then a else 0) + (if k = j then b else 0)

def RootTests (L : (Fin 4 → ℝ) → Prop) : Prop :=
  L (omitState 0) ∧ ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 2/3 ∧ L (rootShare i j a b)

variable {L : (Fin 4 → ℝ) → Prop}

theorem root_tests_of_omit (h : ∀ i, L (omitState i)) : RootTests L := by
  refine ⟨h 0,fun i j hi hj hn => ⟨1/3,1/3,by norm_num,by norm_num,by norm_num,?_⟩⟩
  obtain ⟨k,hk⟩ : ∃ k, rootShare i j (1/3) (1/3) = omitState k := by
    have hex : ∀ u v : Fin 4, u ≠ 0 → v ≠ 0 → u ≠ v → ∃ k, ∀ s : Fin 4,
        (if s = 0 then 1 else 0 : ℕ) + (if s = u then 1 else 0) + (if s = v then 1 else 0)
           = if k = s then 0 else 1 := by decide
    obtain ⟨k,hk⟩ := hex i j hi hj hn
    refine ⟨k,funext fun s => ?_⟩
    specialize hk s
    unfold rootShare omitState
    split_ifs at hk ⊢ <;> norm_num at hk ⊢
  rw [hk]
  exact h k

theorem RootTests.positive (h : RootTests L) (s : Fin 4) : ∃ p, L p ∧ 0 < p s := by
  by_cases hs : s = 0
  · obtain ⟨a,b,_,_,_,hl⟩ := h.2 1 2 (by decide) (by decide) (by decide)
    exact ⟨_,hl,by norm_num [hs,rootShare,show (0:Fin 4) ≠ 2 by decide]⟩
  exact ⟨_,h.1,by norm_num [omitState,Ne.symm hs]⟩

theorem RootTests.bound (h : RootTests L) (z : Fin 4 → ℝ)
    (hc : ∀ p, L p → ∑ k, p k * z k ≤ 0) : PriceBound z := by
  constructor
  · have hs := hc _ h.1
    norm_num [Fin.sum_univ_four,omitState,show (0:Fin 4) ≠ 2 by decide,show (0:Fin 4) ≠ 3 by decide] at hs
    linarith
  · intro i j hi hj hn
    obtain ⟨a,b,ha,hb,hs,hl⟩ := h.2 i j hi hj hn
    have ht := hc _ hl
    simp only [rootShare,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,
      if_true] at ht
    rcases le_total (z i) (z j) with hij|hij
    · left
      linarith [mul_le_mul_of_nonneg_left hij hb,congrArg (fun t => t * z i) hs]
    · right
      linarith [mul_le_mul_of_nonneg_left hij ha,congrArg (fun t => t * z j) hs]

#print axioms root_tests_of_omit
#print axioms RootTests.bound
end
end RailBridge.Paired
