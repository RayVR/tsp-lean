import LowRates
import OddInterior
import ForkComparison
import CyclePrices

/-!
# A single comparison with a second prescribed star

Omit exactly one comparison edge. When the second vertex differs from
the root, each of its three splits occurs equally often. At most two
other nonroot vertices can exceed one sixth monochrome probability.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {f : E} {r : Fin 4 → E}

/-- All marks and the distant comparison have frequency two thirds.
The final split counts allow extraction of a triple with two differences. -/
theorem odd_comparison_rows (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) {t : V} {b : ℕ}
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (s : Fin 4) {A B : V → E}
    (hf : (b = 2 ∧ t = u ∧ f ∉ star g u) ∨
      ((b = 2 ∨ b = 8 ∧ CircuitCuts g u 13 2) ∧ t ≠ u ∧ r 0 ≠ f ∧ f ∈ star g t))
    (hm : ∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) :
    ∃ J : Finset V, J.card ≤ (if t = u then 0 else 2) ∧
    ∃ q : ℕ, 0 < q ∧ ∃ x : Fin (3*q) → E → Bool,
      (∀ i, Parity g (x i)) ∧
      (∀ v, v ≠ u → (∑ i, if x i (A v) = x i (B v) then 0 else 1 : ℕ) = 2*q) ∧
      (∀ v, v ≠ u → ∀ d ∈ star g v, ∀ e ∈ star g v,
        (∑ i, if x i d = x i e then 0 else 1 : ℕ) ≤ 2*q) ∧
      (∀ v, v ≠ u → v ∉ J →
        b * (∑ i, if ∀ e ∈ star g v, x i e = x i (A v) then 1 else 0 : ℕ) ≤ q) ∧
      (t ≠ u → ∀ p : Fin 4 → E, Function.Injective p → univ.image p = star g t →
        let n (k : Fin 4) : ℕ := ∑ i, if cutState (x i ∘ p) = k then 1 else 0
        n 0 = 0 ∧ n 1 = q ∧ n 2 = q ∧ n 3 = q) ∧
      (let D i := decide (x i (r 0) ≠ x i f)
       let n (k : Fin 4) : ℕ := ∑ i, if cutState (x i ∘ r) = k then 1 else 0
       (∑ i, (D i).toNat) = 2*q ∧
       (s = 0 → n 1 = q ∧ n 2 = q ∧ n 3 = q) ∧
       (s ≠ 0 → n 0 = q ∧ n s = 0 ∧ ∀ a, a ≠ 0 →
         (∑ i, if cutState (x i ∘ r) = a ∧ D i = false then 1 else 0 : ℕ) ≤
          ∑ i, if cutState (x i ∘ r) = a ∧ D i = true then 1 else 0)) := by
  let j := if s = 0 then (1 : Fin 4) else s
  have hj : j ≠ 0 := by by_cases h : s = 0 <;> simp [j,h]
  let M (v : V) : Finset E := if v = u then {r 0,r j} else {A v,B v}
  have hr' (k) : r k ∈ star g u := hi ▸ mem_image_of_mem r (mem_univ k)
  have hM (v) : M v ⊆ star g v ∧ (M v).card = 2 := by
    by_cases hv : v = u
    · subst v
      rw [show M u = _ from if_pos rfl]
      exact ⟨by simp [insert_subset_iff,hr'],card_pair (hr.ne hj.symm)⟩
    rw [show M v = _ from if_neg hv]
    exact ⟨by simp [insert_subset_iff,(hm v).1,(hm v).2.1],card_pair (hm v).2.2⟩
  obtain ⟨J,hJ,D,hd,hpin,q,hq,X,hX,hroot,hcmp,hmark,hpair,hmono⟩ :
      ∃ J : Finset V, J.card ≤ (if t = u then 0 else 2) ∧ ∃ D : Finset E,
        ((star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
          (s ≠ 0 ∧ (star g u ∩ D).card = 2 ∧ r 0 ∉ D)) ∧
        (t ≠ u → (star g t ∩ D).card = 1) ∧
      ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E, (∀ i, EvenState g (X i)) ∧
        (∀ e ∈ star g u ∪ star g t,
          (∑ i, if e ∈ X i then 1 else 0 : ℕ) = if e ∈ D then 0 else 2*q) ∧
        (((∀ i, r 0 ∉ X i) ∧ (∑ i, if f ∈ X i then 1 else 0 : ℕ) = 2*q ∧ s = 0) ∨
          ((∀ i, f ∉ X i) ∧ (∑ i, if r 0 ∈ X i then 1 else 0 : ℕ) = 2*q)) ∧
        (∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = 2*q) ∧
        (∀ v, v ≠ u → ∀ B ⊆ star g v, B.card = 2 →
          (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) ≤ 2*q) ∧
        ∀ v, v ≠ u → v ∉ J → b *
          (∑ i, if ∀ e ∈ star g v, decide (e ∈ X i) = decide (A v ∈ X i) then 1 else 0 : ℕ) ≤ q := by
    rcases hf with ⟨rfl,rfl,hf⟩|⟨hb',htu,he,hf⟩
    case inr =>
      obtain ⟨J,hJ,D,hroot,hpin,q,hq,X,hX,hcount,hzero,hfreq,hmark,hpair,hmono⟩ :=
        matching_rows hg hl h6 hn (hr' 0) htu hf he s hb' hM
      refine ⟨J,by simpa [htu] using hJ,D,hroot,fun _ => hpin,q,hq,X,hX,hcount,
        .inr ⟨hzero,hfreq⟩,hmark,hpair,fun v hv hj => ?_⟩
      exact (Nat.mul_le_mul_right _ (by split <;> omega)).trans (hmono v hv hj (A v))
    let d := if s = 0 then r 0 else f
    obtain ⟨p,hp,ho,hroot,hd,ha,ht,hodd⟩ := comparison_rates hg hl h6 hn hM (hr' 0) hf s
    obtain ⟨q,hq,X,hX,hfreq,hmark⟩ := spread_rates hg hl h6 hn hM (r := 1) (l := 1)
      (by decide) le_rfl hp (D := {d})
      (by intro f d F c hbig _; rw [card_singleton]; omega) ho ht
    have hzero (d) (hd : p d = 0) (i) : d ∉ X i := by
      have hh := hfreq d
      rw [hd,mul_zero,sum_eq_zero_iff] at hh
      simpa using hh i (mem_univ _)
    have htwo (d) (hd : p d = 2) : (∑ i, if d ∈ X i then 1 else 0 : ℕ) = 2*q := by
      rw [hfreq,hd,mul_comm]
    refine ⟨∅,by simp,{d},.inl ?_,by simp,q,hq,X,hX,?_,?_,fun v => (hmark v).trans (mul_comm _ _),
      fun v hv => odd_rate_pair hg hX hfreq (hodd v hv).1,fun v hv _ => ?_⟩
    · by_cases h : s = 0 <;> simp [d,h,hr',hf]
    · intro e he
      rw [union_idempotent] at he
      rw [hfreq,hroot _ he]
      simp only [d,mul_comm q,ite_mul,zero_mul]
    · by_cases h : s = 0
      · exact .inl ⟨hzero _ (by simpa [h] using hd),htwo _ (by simpa [h] using ha),h⟩
      exact .inr ⟨hzero _ (by simpa [h] using hd),htwo _ (by simpa [h] using ha)⟩
    exact odd_rate_mono hg hX hfreq (hM v).1 (hM v).2 ((hmark v).trans (mul_comm _ _))
      (hodd v hv).2 (A v)
  let x (i : Fin (3*q)) (e : E) := decide (e ∈ X i)
  have hbit (i e) : (x i e).toNat = if e ∈ X i then 1 else 0 := by
    by_cases h : e ∈ X i <;> simp [x,h]
  have he (i) : Parity g (x i) := by
    intro t
    have hh := CycleMidpoint.degree_even (hX i) t
    rw [inter_comm,← filter_mem_eq_inter,card_filter] at hh
    simpa only [hbit] using hh
  obtain ⟨a,ha,ha',hD⟩ : ∃ a, (∑ i, if a ∈ X i then 1 else 0 : ℕ) = 2*q ∧
      (s ≠ 0 → a = r 0) ∧ ∀ i, decide (x i (r 0) ≠ x i f) = x i a := by
    rcases hcmp with ⟨h,k,l⟩|⟨h,k⟩
    · exact ⟨f,k,fun h => (h l).elim,fun i => by simp [x,h i]⟩
    exact ⟨r 0,k,fun _ => rfl,fun i => by simp [x,h i]⟩
  have hcount (d) (h : d ∈ star g u ∪ star g t) :
      (∑ i, (x i d).toNat) = if d ∈ D then 0 else 2*q := by
    simp only [hbit,hroot _ h]
  obtain ⟨hs0,hs1⟩ := root_counts x r hr D s (by
    intro i
    have := he i u
    rwa [← hi,sum_image hr.injOn] at this) (by rwa [hi])
      (fun k => hcount _ (mem_union_left _ (hr' k))) (by
        intro hs
        have h := hmark u
        simp only [M,if_pos rfl,j,if_neg hs,fun i => mark_count (X i) _ _ (hr.ne (Ne.symm hs))] at h
        exact h)
  refine ⟨J,hJ,q,hq,x,he,fun v hv => ?_,fun v hv a ha b hb => ?_,fun v hv hj' => ?_,
    fun htu p' hp' hi' => ?_,?_,hs0,fun hs => ?_⟩
  · have h := hmark v
    simp only [M,if_neg hv,fun i => mark_count (X i) _ _ (hm v).2.2] at h
    exact h
  · by_cases h : a = b
    · simp [h]
    have hle := hpair v hv {a,b}
      (by simp [insert_subset_iff,ha,hb]) (card_pair h)
    simpa only [fun i => mark_count (X i) a b h] using hle
  · exact hmono v hv hj'
  · have h := (root_counts x p' hp' D 0 (by
        intro i
        have := he i t
        rwa [← hi',sum_image hp'.injOn] at this) (.inl (by rw [hi',hpin htu,if_pos rfl]))
        (fun k => hcount _ (mem_union_right _ (hi' ▸ mem_image_of_mem p' (mem_univ k))))
        (by simp)).1 rfl
    intro n
    have ht : n 0 + n 1 + n 2 + n 3 = 3*q := by
      rw [← Fin.sum_univ_four n]
      unfold n
      rw [sum_comm]
      simp
    change n 1 = q ∧ n 2 = q ∧ n 3 = q at h
    exact ⟨by rw [h.1,h.2.1,h.2.2] at ht; omega,h⟩
  · simp only [hD,hbit,ha]
  simpa only [hD,ha' hs] using hs1 hs

#print axioms odd_comparison_rows
end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {f : E} {r : Fin 4 → E}
    {w : E → ℝ} {C : Option V → (E → Bool) → ℝ}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem uniform_charge {q : ℕ} (k : Fin (3*q) → Fin 4) (z : Fin 4 → ℝ)
    (hz : z 1 + z 2 + z 3 ≤ 0)
    (hk : let n (a : Fin 4) : ℕ := ∑ i, if k i = a then 1 else 0
          n 0 = 0 ∧ n 1 = q ∧ n 2 = q ∧ n 3 = q) :
    ∑ i, z (k i) ≤ 0 := by
  let n (a : Fin 4) : ℕ := ∑ i, if k i = a then 1 else 0
  have he : ∑ a, (n a : ℝ) * z a = ∑ i, z (k i) := by
    unfold n
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,
      one_mul,zero_mul]
    rw [sum_comm]
    simp
  change n 0 = 0 ∧ n 1 = q ∧ n 2 = q ∧ n 3 = q at hk
  rw [← he,Fin.sum_univ_four,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2,Nat.cast_zero,zero_mul,zero_add,
    ← mul_add,← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hz

/-- The coloring distribution before any repair. The comparison and
the root counts do not depend on the choice of the repairs. -/
theorem comparison_sample (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V)) {t : Option V}
    (hr : Ports g r) (s : Fin 4)
    {T : Option V} {b : ℕ}
    (hrow : (b = 2 ∧ T = none ∧ f ∉ star g none) ∨
      ((b = 2 ∨ b = 8 ∧ CircuitCuts g none 13 2) ∧ T ≠ none ∧ r 0 ≠ f ∧ f ∈ star g T))
    (hT : t ≠ none → T = t)
    (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v))
    (hc' : t ≠ none → ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = star g t ∧
      ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ x, C t x = z (cutState (x ∘ p)))
    (h0 : C none = fun _ => 0) :
    ∃ J : Finset (Option V), J.card ≤ (if T = none then 0 else 2) ∧
    ∃ A : Option V → E, (∀ v, A v ∈ star g v) ∧
    ∃ q : ℕ, 0 < q ∧ ∃ x : Fin (3*q) → E → Bool,
      (∀ i, Parity g (x i)) ∧ (∑ i, ∑ v, C v (x i)) ≤ 0 ∧
      (let a := (3 * (q:ℝ))⁻¹
       0 < a ∧ (∑ _ : Fin (3*q), a) = 1 ∧
       ∀ v : V, (∑ i, if ∀ e ∈ star g (some v), x i e = x i (A (some v)) then a else 0) ≤
         if some v = T then 0 else if some v ∈ J then 1/3 else if b = 2 then 1/6 else 1/24) ∧
      (let D i := decide (x i (r 0) ≠ x i f)
       let n (k : Fin 4) : ℕ := ∑ i, if cutState (x i ∘ r) = k then 1 else 0
       (∑ i, (D i).toNat) = 2*q ∧
       (s = 0 → n 1 = q ∧ n 2 = q ∧ n 3 = q) ∧
       (s ≠ 0 → n 0 = q ∧ n s = 0 ∧ ∀ a, a ≠ 0 →
         (∑ i, if cutState (x i ∘ r) = a ∧ D i = false then 1 else 0 : ℕ) ≤
          ∑ i, if cutState (x i ∘ r) = a ∧ D i = true then 1 else 0)) := by
  let C' (v) := if v = t then fun _ => 0 else C v
  have hC' (v) : StarPrice (star g v) (C' v) := by
    unfold C'
    split
    · exact StarPrice.zero (hg.degree v)
    exact hC v ‹_›
  choose A B F ha hb hc hab _ _ hprice using fun v => (hC' v).pairs
  have hb' : b = 2 ∨ b = 8 := hrow.elim (fun h => .inl h.1)
    (fun h => h.1.imp_right And.left)
  obtain ⟨J,hJ,q,hq,x,hx,hm,hpair,hmono,hpin,hd,hz,hs⟩ :=
    odd_comparison_rows hg hl h6 hn hr.1 hr.2 s hrow (fun v => ⟨ha v,hb v,hab v⟩)
  let a := (3 * (q:ℝ))⁻¹
  have hpos : 0 < a := by unfold a; positivity
  have ht : (∑ _ : Fin (3*q), a) = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  let m (v : V) : ℝ := if some v = T then 0 else if some v ∈ J then 1/3
    else if b = 2 then 1/6 else 1/24
  have hmon (v : V) :
      (∑ i, if ∀ e ∈ star g (some v), x i e = x i (A (some v)) then a else 0) ≤ m v := by
    let M i := ∀ e ∈ star g (some v), x i e = x i (A (some v))
    by_cases hvt : some v = T
    · obtain ⟨p,hp,hi⟩ := number_star _ (hg.degree T)
      have hzero := (hpin (hvt ▸ Option.some_ne_none v) p hp hi).1
      rw [show m v = 0 from if_pos hvt]
      refine sum_nonpos fun i _ => ?_
      split
      next h =>
        have he (k : Fin 4) : x i (p k) = x i (A (some v)) :=
          h _ (by rw [hvt,← hi]; exact mem_image_of_mem _ (mem_univ _))
        have hs' : cutState (x i ∘ p) = 0 := by simp [cutState,he]
        have hz' := single_le_sum (f := fun j =>
          if cutState (x j ∘ p) = 0 then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)
        simp [hzero,hs'] at hz'
      exact le_rfl
    have h₁ : b * (∑ i, if M i then 1 else 0 : ℕ) ≤ if some v ∈ J then b*q else q := by
      split
      · have h : (∑ i, if M i then 1 else 0 : ℕ) +
            (∑ i, if x i (A (some v)) = x i (B (some v)) then 0 else 1 : ℕ) ≤ 3*q := by
          rw [← sum_add_distrib]
          conv => rhs; rw [show 3*q = ∑ _ : Fin (3*q), 1 by simp]
          apply sum_le_sum
          intro i _
          by_cases hh : M i
          · simp [hh,hh _ (hb _)]
          simp [hh]
          split <;> decide
        rw [hm _ (by simp)] at h
        rcases hb' with rfl|rfl <;> omega
      exact hmono _ (by simp) ‹_›
    have hlu := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₁) hpos.le
    unfold M at hlu
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      mul_left_comm a (b:ℝ),mul_sum _ _ a,mul_ite,mul_one,mul_zero] at hlu
    have ha' : a * q = 1/3 := by unfold a; field_simp; ring
    rcases hb' with rfl|rfl <;> by_cases hv : some v ∈ J <;>
      norm_num [m,hvt,hv] at hlu ⊢ <;> linarith only [hlu,ha']
  have hcharge : (∑ i, ∑ v, C v (x i)) ≤ 0 := by
    rw [sum_comm]
    refine sum_nonpos fun v _ => ?_
    by_cases hv : v = none
    · simp [hv,h0]
    by_cases hvt : v = t
    · subst v
      obtain ⟨p,hp,hi,z,hz,hc⟩ := hc' hv
      simp_rw [hc]
      rw [hT hv] at hpin
      exact uniform_charge (fun i => cutState (x i ∘ p)) z hz (hpin hv p hp hi)
    have h := price_count hq (A v) (B v) (F v) (hprice v) x (fun i => hx i _)
      (hm v hv) (hpair v hv _ (ha v) _ (hc v))
    simpa only [C',if_neg hvt] using h
  exact ⟨J,hJ,A,ha,q,hq,x,hx,hcharge,⟨hpos,ht,hmon⟩,hd,hz,hs⟩

#print axioms comparison_sample

/-- A second prescribed star only needs the sum bound on its split prices.
A nonzero test uses the same split in both split rows. -/
theorem circuit_comparison (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V)) {t : Option V}
    (hr : Ports g r) (s : Fin 4)
    (hf : (t = none ∧ f ∉ star g none) ∨ (t ≠ none ∧ r 0 ≠ f ∧ f ∈ star g t))
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v))
    (hc' : t ≠ none → ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = star g t ∧
      ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ x, C t x = z (cutState (x ∘ p)))
    (h0 : C none = fun _ => 0)
    (o : V)
    (hcost : ∀ l : ℝ, 0 ≤ l → (∃ e, l < w e) →
      let P := univ.filter (fun e => l < w e)
      let Q := clusters (interior g o) (univ \ P) univ
      CircuitCuts g none 13 2 ∨
        ∀ m : Finset V → ℝ, (∀ B ∈ Q.parts, m B ≤ 1/3) →
          (∑ B ∈ Q.parts, max (6 * m B - 1) 0) ≤ ((if t = none then 0 else 2 : ℕ) : ℝ) →
        ∃ z : Finset V → ℝ, (∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) ∧
          CircuitPackingBound g Q z (2 + P.card / 6 -
            ∑ B ∈ Q.parts, (2 * z B + (1 - z B) * m B))) :
    ∃ j y H, testRows g none r s j y H ∧
      (∑ i, if y i (r 0) = y i f then 0 else 1 : ℕ) = 2 ∧
      (∑ i, rowExcess w C (y i) (H i)) ≤ 0 := by
  obtain ⟨T,b,hrow,hT,hcut⟩ : ∃ (T : Option V) (b : ℕ),
      ((b = 2 ∧ T = none ∧ f ∉ star g none) ∨
        ((b = 2 ∨ b = 8 ∧ CircuitCuts g none 13 2) ∧ T ≠ none ∧ r 0 ≠ f ∧ f ∈ star g T)) ∧
      (t ≠ none → T = t) ∧
      ((CircuitCuts g none 13 2 ∧ b = 8 ∧ T ≠ none) ∨
        (¬ CircuitCuts g none 13 2 ∧ b = 2 ∧ T = t)) := by
    by_cases h : CircuitCuts g none 13 2
    · rcases hf with ⟨rfl,hf⟩|hf
      · have hv : f ∈ star g (g f).1 := (CycleMidpoint.star_iff hl).mpr (.inl rfl)
        have hne : (g f).1 ≠ none := fun h' => hf (h' ▸ hv)
        have he : r 0 ≠ f := fun h' =>
          hf (h' ▸ hr.2 ▸ mem_image_of_mem r (mem_univ 0))
        exact ⟨_,8,.inr ⟨.inr ⟨rfl,h⟩,hne,he,hv⟩,by simp,.inl ⟨h,rfl,hne⟩⟩
      exact ⟨t,8,.inr ⟨.inr ⟨rfl,h⟩,hf⟩,fun _ => rfl,.inl ⟨h,rfl,hf.1⟩⟩
    exact ⟨t,2,hf.imp (fun h' => ⟨rfl,h'⟩) (fun h' => ⟨.inl rfl,h'⟩),
      fun _ => rfl,.inr ⟨h,rfl,rfl⟩⟩
  obtain ⟨J,hJ,A,ha,q,hq,x,hx,hcharge,⟨hpos,ht,hmon⟩,hd,hz,hs⟩ :=
    comparison_sample hg hl h6 hn hr s hrow hT hC hc' h0
  let a := (3 * (q:ℝ))⁻¹
  let m (v : V) : ℝ := if some v = T then 0 else if some v ∈ J then 1/3
    else if b = 2 then 1/6 else 1/24
  have hm' (v) : m v ≤ 1/3 := by unfold m; split_ifs <;> norm_num
  have hrate (Q : Finpartition (univ : Finset V)) (y : Finset V → V)
      (hy : ∀ B ∈ Q.parts, y B ∈ B) :
      (∑ B ∈ Q.parts, max (6 * m (y B) - 1) 0) ≤ ((if T = none then 0 else 2 : ℕ) : ℝ) := by
    have he (B) : max (6 * m (y B) - 1) 0 ≤ (if some (y B) ∈ J then (1:ℝ) else 0) := by
      unfold m
      split_ifs <;> norm_num
    refine le_trans (sum_le_sum fun B _ => he B) ?_
    rw [sum_boole]
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card_of_injOn (some ∘ y) (fun B hB => (mem_filter.mp hB).2) ?_) hJ
    intro B hB D hD heq
    have hb := (mem_filter.mp hB).1
    have hd := (mem_filter.mp hD).1
    exact (Q.part_eq_of_mem hb (hy B hb)).symm.trans
      (Q.part_eq_of_mem hd (Option.some.inj heq ▸ hy D hd))
  obtain ⟨H,hH,hpaid⟩ := repair_levels (x := x) hg o (fun _ => hpos.le) hw (by
    rintro l hl' P rfl F hF
    by_cases hpaid : ∃ e, l < w e
    case neg =>
      have hfree (e) : e ∉ univ.filter (fun e => l < w e) :=
        fun he => hpaid ⟨e,(mem_filter.mp he).2⟩
      refine le_trans (b := 0) (sum_nonpos fun i _ => ?_) (sum_nonneg fun _ _ => by norm_num)
      have hr := connected_rank (S := univ) (F := ∅)
        (by rw [union_empty]; exact interior_connected hg o) (F i)
        (fun e _ => hF i e (.inr (hfree e)))
      simp [Nat.eq_zero_of_le_zero (by simpa using hr : (univ.image (F i)).card - 1 ≤ 0)]
    rcases hcut with ⟨hcuts,hb,hne⟩|⟨hnocut,_,heq⟩
    · let Q := clusters (interior g o) (univ \ univ.filter fun e => l < w e) univ
      have h14 : CircuitCuts g none 14 (if T = none then 1 else 2) := by
        rw [if_neg hne,circuitCuts_iff_pair (.inr rfl) hg hl]
        exact (circuitCuts_iff_pair (.inl rfl) hg hl none).mp hcuts
      obtain ⟨y,hy,hy'⟩ := boundary_representatives (K := 14) Q o T
        (fun h => (hne h).elim) m hm' (fun _ h => if_pos h) (by
        intro y hy
        have he (B) : max (3 * ((14:ℝ) - 4) * m (y B) - (14 - (12:ℝ))) 0 ≤
            8 * max (6 * m (y B) - 1) 0 := by
          unfold m
          simp [hb]
          split_ifs <;> norm_num
        refine le_trans (sum_le_sum fun B _ => he B) ?_
        rw [← mul_sum]
        have := hrate Q y hy
        norm_num [hne] at this ⊢
        linarith)
      exact level_boundary_rank hg hl h14 (by decide) o (fun _ => hpos.le) ht hx
        (fun v => A (some v)) (fun _ => ha _) m hmon _ F hF y hy hy'
    have hpack := (hcost l hl' hpaid).resolve_left hnocut
    refine level_circuit_rank hg hl o (fun _ => hpos.le) ht hx (fun v => A (some v))
      (fun _ => ha _) m hmon _ F hF ?_
    intro Q y hy
    exact hpack (m ∘ y) (fun _ _ => hm' _) (by simpa only [heq] using hrate Q y hy))
  have htotal : (∑ i, rowExcess w C (x i) (H i)) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hpos
    have hconst : a * (∑ _ : Fin (3*q), ∑ d, w d) = ∑ d, w d := by
      rw [mul_sum,← sum_mul,ht,one_mul]
    simp only [rowExcess,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [mul_sub,mul_add,hconst,mul_left_comm a]
    rw [← mul_sum] at hpaid
    exact sub_nonpos.mpr ((add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hpos.le hcharge)).trans hpaid)
  obtain ⟨j,t,hj,hstate,hD,hcost'⟩ := select_two hq s (fun i => cutState (x i ∘ r))
    (fun i => decide (x i (r 0) ≠ x i f)) (fun i => rowExcess w C (x i) (H i))
    ⟨hz,fun h => ⟨(hs h).1,(hs h).2.1⟩⟩ hd (fun h => (hs h).2.2) htotal
  refine ⟨j,x ∘ t,H ∘ t,⟨hj,fun _ => hx _,fun i b => away_of_interior (hH (t i) o b),
    hstate⟩,?_,hcost'⟩
  refine (sum_congr rfl fun i _ => ?_).trans hD
  by_cases h : x (t i) (r 0) = x (t i) f <;> simp [h]

/-- Compare two different root edges and omit the second edge. -/
theorem matching_reply (hn : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ v, StarPrice (star g v) (C v))
    (h0 : C none = fun _ => 0) (o : V) (hcuts : CircuitCuts g none 13 2) :
    PriceReply g none w C := by
  by_contra hbad
  obtain ⟨r,hr,hi⟩ := number_star _ (hg.degree none)
  obtain ⟨s,hfail⟩ := test_of_failure hg hC hr hi hbad
  obtain ⟨a,ha⟩ := arms_of_simple (h6.simple hg hn) hr hi
  let t := (a 1).val
  have ht : t ≠ none := (a 1).property
  have hf : r 1 ∈ star g t := (ha.incident 1 (a 1)).mpr rfl
  obtain ⟨p,hp,hpi,z,hz,hz'⟩ := hC t
  obtain ⟨j,y,H,hy,_,hcost⟩ := circuit_comparison hg hl h6 hn
    (t := t) (f := r 1) ⟨hr,hi⟩ s (.inr ⟨ht,hr.ne (by decide),hf⟩) hw
    (fun v _ => hC v) (fun _ => ⟨p,hp,hpi,z,hz.1,hz'⟩) h0 o
    (fun _ _ _ => .inl hcuts)
  exact (not_le.mpr (hfail j y H hy)) hcost

#print axioms circuit_comparison
#print axioms matching_reply
end
end RailBridge.Paired
