import OddPinned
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
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) {t : V}
    (hf : (t = u ∧ f ∉ star g u) ∨ (r 0 ∉ star g t ∧ f ∈ star g t))
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (s : Fin 4) {A B : V → E}
    (hm : ∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) :
    ∃ J : Finset V, J.card ≤ (if t = u then 0 else 2) ∧
    ∃ q : ℕ, 0 < q ∧ ∃ x : Fin (3*q) → E → Bool,
      (∀ i, Parity g (x i)) ∧
      (∀ v, v ≠ u → (∑ i, if x i (A v) = x i (B v) then 0 else 1 : ℕ) = 2*q) ∧
      (∀ v, v ≠ u → ∀ d ∈ star g v, ∀ e ∈ star g v,
        (∑ i, if x i d = x i e then 0 else 1 : ℕ) ≤ 2*q) ∧
      (∀ v, v ≠ u → v ∉ J →
        2 * (∑ i, if ∀ e ∈ star g v, x i e = x i (A v) then 1 else 0 : ℕ) ≤ q) ∧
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
  obtain ⟨J,hJ,D,hc,p,hp,ho,hroot,hd,hpin,hcmp,ht,hodd⟩ :
      ∃ J : Finset V, J.card ≤ (if t = u then 0 else 2) ∧
      ∃ D : Finset E, D.card ≤ 2 ∧ ∃ p : E → ℕ, (∀ e, p e ≤ 2) ∧
        (∀ e ∉ D, 1 ≤ p e) ∧ (∀ e ∈ star g u ∪ star g t, p e = if e ∈ D then 0 else 2) ∧
        ((star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
          (s ≠ 0 ∧ (star g u ∩ D).card = 2 ∧ r 0 ∉ D)) ∧
        (t ≠ u → (star g t ∩ D).card = 1) ∧
        ((p (r 0) = 0 ∧ p f = 2 ∧ s = 0) ∨ (p (r 0) = 2 ∧ p f = 0)) ∧
        (∀ v, PairTriangle 3 p (M v) 2 ∧ PairTriangle 3 p (star g v \ M v) 2) ∧
        ∀ v, v ≠ u →
          (Odd (∑ e ∈ star g v, p e) ∨ ∀ e ∈ star g v, Even (p e)) ∧
          (v ∉ J → (∑ e ∈ M v, p e) ≠ ∑ e ∈ star g v \ M v, p e) := by
    rcases hf with ⟨rfl,hf⟩|⟨hft,hf⟩
    · let d := if s = 0 then r 0 else f
      obtain ⟨p,hp,ho,hroot,hd,ha,ht,hodd⟩ := comparison_rates hg hl h6 hn hM (hr' 0) hf s
      refine ⟨∅,by simp,{d},by simp,p,hp,ho,by simpa using hroot,.inl ?_,
        by simp,?_,ht,fun v hv => ⟨(hodd v hv).1,fun _ => (hodd v hv).2⟩⟩
      · by_cases h : s = 0 <;> simp [d,h,hr',hf]
      by_cases h : s = 0
      · exact .inl ⟨by simpa [h] using hd,by simpa [h] using ha,h⟩
      exact .inr ⟨by simpa [h] using ha,by simpa [h] using hd⟩
    have htu : t ≠ u := fun h => hft (h ▸ hr' 0)
    obtain ⟨D,hs,hc,hd,hpin,h₁,h₂,hroot,hcmp⟩ :=
      pinned_omissions hg hl h6 hn (hM u).1 (hM u).2 (hr' 0) hft hf s
    obtain ⟨J,hJ,p,hp,ho,hhigh,ht,hodd⟩ := pinned_rates hg hl h6 hn hM htu hs hc hd hpin h₁ h₂
    refine ⟨J,by simpa [htu] using hJ,D,hc,p,hp,ho,hhigh,?_,fun _ => by rw [inter_comm,hpin],
      ?_,ht,hodd⟩
    · refine hroot.imp id ?_
      exact fun h => ⟨h.1,h.2,hcmp.elim (fun h' => (h.1 h'.2.2).elim) And.left⟩
    rw [hhigh _ (mem_union_left _ (hr' 0)),hhigh _ (mem_union_right _ hf)]
    rcases hcmp with ⟨h,k,l⟩|⟨h,k⟩
    · exact .inl ⟨if_pos h,if_neg k,l⟩
    exact .inr ⟨if_neg h,if_pos k⟩
  obtain ⟨q,hq,X,hX,hfreq,hmark⟩ := two_omissions hg hl h6 hn hM hp hc ho ht
  let x (i : Fin (3*q)) (e : E) := decide (e ∈ X i)
  have hbit (i e) : (x i e).toNat = if e ∈ X i then 1 else 0 := by
    by_cases h : e ∈ X i <;> simp [x,h]
  have he (i) : Parity g (x i) := by
    intro t
    have hh := CycleMidpoint.degree_even (hX i) t
    rw [inter_comm,← filter_mem_eq_inter,card_filter] at hh
    simpa only [hbit] using hh
  have hzero (i d) (hd : p d = 0) : x i d = false := by
    have hh := hfreq d
    rw [hd,mul_zero,sum_eq_zero_iff] at hh
    simpa [x] using hh i (mem_univ _)
  obtain ⟨a,ha,ha',hD⟩ : ∃ a, p a = 2 ∧ (s ≠ 0 → a = r 0) ∧
      ∀ i, decide (x i (r 0) ≠ x i f) = x i a := by
    rcases hcmp with ⟨h,k,l⟩|⟨h,k⟩
    · exact ⟨f,k,fun h => (h l).elim,fun i => by simp [hzero i _ h]⟩
    exact ⟨r 0,h,fun _ => rfl,fun i => by simp [hzero i _ k]⟩
  have hcount (d) (h : d ∈ star g u ∪ star g t) :
      (∑ i, (x i d).toNat) = if d ∈ D then 0 else 2*q := by
    simp only [hbit,hfreq,hroot _ h]
    split <;> simp [mul_comm]
  obtain ⟨hs0,hs1⟩ := root_counts x r hr D s (by
    intro i
    have := he i u
    rwa [← hi,sum_image hr.injOn] at this) (by rwa [hi])
      (fun k => hcount _ (mem_union_left _ (hr' k))) (by
        intro hs
        have h := hmark u
        simp only [M,if_pos rfl,j,if_neg hs,fun i => mark_count (X i) _ _ (hr.ne (Ne.symm hs))] at h
        exact h.trans (mul_comm _ _))
  refine ⟨J,hJ,q,hq,x,he,fun v hv => ?_,fun v hv a ha b hb => ?_,fun v hv hj' => ?_,
    fun htu p' hp' hi' => ?_,?_,hs0,fun hs => ?_⟩
  · have h := hmark v
    simp only [M,if_neg hv,fun i => mark_count (X i) _ _ (hm v).2.2] at h
    exact h.trans (mul_comm _ _)
  · by_cases h : a = b
    · simp [h]
    have hle := odd_rate_pair hg hX hfreq (hodd v hv).1 {a,b}
      (by simp [insert_subset_iff,ha,hb]) (card_pair h)
    simpa only [fun i => mark_count (X i) a b h] using hle
  · exact odd_rate_mono hg hX hfreq (hM v).1 (hM v).2 ((hmark v).trans (mul_comm _ _))
      ((hodd v hv).2 hj') (A v)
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
  · simp only [hD,hbit,hfreq,ha,mul_comm q]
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

/-- A second prescribed star only needs the sum bound on its split prices.
A nonzero test uses the same split in both split rows. -/
theorem circuit_comparison (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V)) {t : Option V}
    (hf : (t = none ∧ f ∉ star g none) ∨ (r 0 ∉ star g t ∧ f ∈ star g t))
    (hr : Ports g r) (s : Fin 4)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v))
    (hc' : t ≠ none → ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = star g t ∧
      ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ x, C t x = z (cutState (x ∘ p)))
    (h0 : C none = fun _ => 0)
    (o : V)
    (hcost : ∀ l : ℝ, 0 ≤ l →
      let P := univ.filter (fun e => l < w e)
      let Q := clusters (interior g o) (univ \ P) univ
      CircuitCuts g none (if t = none then 1 else 2) ∨
        ∀ m : Finset V → ℝ, (∀ B ∈ Q.parts, m B ≤ 1/3) →
          (∑ B ∈ Q.parts, max (6 * m B - 1) 0) ≤ ((if t = none then 0 else 2 : ℕ) : ℝ) →
        ∃ z : Finset V → ℝ, (∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) ∧
          CircuitPackingBound g Q z (2 + P.card / 6 -
            ∑ B ∈ Q.parts, (2 * z B + (1 - z B) * m B))) :
    ∃ j y H, testRows g none r s j y H ∧
      (∑ i, if y i (r 0) = y i f then 0 else 1 : ℕ) = 2 ∧
      (∑ i, rowExcess w C (y i) (H i)) ≤ 0 := by
  let C' (v) := if v = t then fun _ => 0 else C v
  have hC' (v) : StarPrice (star g v) (C' v) := by
    unfold C'
    split
    · exact StarPrice.zero (hg.degree v)
    exact hC v ‹_›
  choose A B F ha hb hc hab _ _ hprice using fun v => (hC' v).pairs
  obtain ⟨J,hJ,q,hq,x,hx,hm,hpair,hmono,hpin,hd,hz,hs⟩ :=
    odd_comparison_rows hg hl h6 hn hf hr.1 hr.2 s (fun v => ⟨ha v,hb v,hab v⟩)
  let a := (3 * (q:ℝ))⁻¹
  have hpos : 0 < a := by unfold a; positivity
  have ht : (∑ _ : Fin (3*q), a) = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  let m (v : V) : ℝ := if some v = t then 0 else if some v ∈ J then 1/3 else 1/6
  have hmon (v : V) :
      (∑ i, if ∀ e ∈ star g (some v), x i e = x i (A (some v)) then a else 0) ≤ m v := by
    let M i := ∀ e ∈ star g (some v), x i e = x i (A (some v))
    by_cases hvt : some v = t
    · obtain ⟨p,hp,hi⟩ := number_star _ (hg.degree t)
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
    have h₁ : 2 * (∑ i, if M i then 1 else 0 : ℕ) ≤ if some v ∈ J then 2*q else q := by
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
        omega
      exact hmono _ (by simp) ‹_›
    have hlu := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₁) hpos.le
    unfold M at hlu
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      mul_left_comm a (2:ℝ),mul_sum _ _ a,mul_ite,mul_one,mul_zero] at hlu
    have ha' : a * q = 1/3 := by unfold a; field_simp; ring
    by_cases hv : some v ∈ J <;> simp only [m,hvt,hv,↓reduceIte] at hlu ⊢ <;>
      linarith only [hlu,ha']
  have hm' (v) : m v ≤ 1/3 := by unfold m; split_ifs <;> norm_num
  have hrate (Q : Finpartition (univ : Finset V)) (y : Finset V → V)
      (hy : ∀ B ∈ Q.parts, y B ∈ B) :
      (∑ B ∈ Q.parts, max (6 * m (y B) - 1) 0) ≤ ((if t = none then 0 else 2 : ℕ) : ℝ) := by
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
    rintro l hl' P rfl b hb'
    rcases hcost l hl' with hcuts|hpack
    · let Q := clusters (interior g o) (univ \ univ.filter fun e => l < w e) univ
      obtain ⟨y,hy,hy'⟩ := boundary_representatives Q o t m hm' (fun _ h => if_pos h) (hrate Q)
      exact level_boundary_rank hg hl hcuts o (fun _ => hpos.le) ht hx (fun v => A (some v))
        (fun _ => ha _) m hmon _ b hb' y hy hy'
    refine level_circuit_rank hg hl o (fun _ => hpos.le) ht hx (fun v => A (some v))
      (fun _ => ha _) m hmon _ b hb' ?_
    intro Q y hy
    exact hpack (m ∘ y) (fun _ _ => hm' _) (hrate Q y hy))
  have hcharge : (∑ i, ∑ v, C v (x i)) ≤ 0 := by
    rw [sum_comm]
    refine sum_nonpos fun v _ => ?_
    by_cases hv : v = none
    · simp [hv,h0]
    by_cases hvt : v = t
    · subst v
      obtain ⟨p,hp,hi,z,hz,hc⟩ := hc' hv
      simp_rw [hc]
      exact uniform_charge (fun i => cutState (x i ∘ p)) z hz (hpin hv p hp hi)
    have h := price_count hq (A v) (B v) (F v) (hprice v) x (fun i => hx i _)
      (hm v hv) (hpair v hv _ (ha v) _ (hc v))
    simpa only [C',if_neg hvt] using h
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

#print axioms circuit_comparison
end
end RailBridge.Paired
