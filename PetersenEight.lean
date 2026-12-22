import PetersenRepair
import ExceptRank
import EvenLoads

/-!
# Eight walks on the graph with one missing vertex

Each row selects a perfect matching. Rows one to three select all spokes.
Each of the next five rows selects one spoke.
Row zero is the initial set. Each of the two copies of a step has its own budget.
-/

namespace Petersen.Repair

open Finset RailBridge Subdivision CutParityLaw

noncomputable section

variable {n : ℕ}

private def factor (j : Fin 9) : Finset Edge :=
  if j.val < 4 then allSpokes else singleSpokeFactor ⟨j.val - 4,by omega⟩

private def zone (s : Fin n) : Fin 3 := ⟨min s.val 2,by omega⟩

/-- Each gap omits the two copies of its step. -/
private def gap (j : Fin 9) (i : Edge) (z : Fin 3) : Bool :=
  decide ((i = 5 ∧ ((z = 0 ∧ j.val ≤ 2) ∨ (z = 1 ∧ (j = 0 ∨ 3 ≤ j.val)))) ∨
    (i = 0 ∧ z = 0 ∧ j ≠ 0))

private def second (j : Fin 9) (i : Edge) (z : Fin 3) : Bool :=
  if i ∈ allSpokes then decide ((5 + i.val - j.val - 1) % 5 < 3)
  else decide ((i ≠ 0 ∨ z ≠ 0) ∧ (j = 1 ∨ j = 2))

private def use (j : Fin 9) (i : Edge) (z : Fin 3) (b : Bool) : ℕ :=
  if i ∈ factor j then if gap j i z then 0 else 1
  else if b = second j i z then 1 else 0

private def row (j : Fin 9) : Copy n → ℕ
  | .inl (i,s,b) => use j i (zone s) b
  | .inr p => cap (factor j) p

/-- The spare copy has no end at the missing vertex. -/
def spare : Copy n → Bool
  | .inl (i,s,b) => decide (i = 0 ∧ s.val = 0 ∧ b = true)
  | .inr _ => false

private theorem at_zero : @row n 0 = initial n := by
  have h : ∀ (i : Edge) (z : Fin 3) (b : Bool), use 0 i z b =
      if i = 5 ∧ z.val < 2 then 0 else if i ∈ allSpokes ∨ b = false then 1 else 0 := by
    decide +kernel
  funext e
  rcases e with ⟨i,s,b⟩|p
  · simp only [row,h,zone,initial,show min s.val 2 < 2 ↔ s.val < 2 by omega]
  · rfl

private theorem use_count : ∀ (i : Edge) (z : Fin 3) (b : Bool),
    (∑ j : Fin 8, use j.succ i z b) =
      if i = 0 ∧ z = 0 ∧ b = true then 0 else 2 * (2 + use 0 i z b) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
  decide +kernel

private theorem cap_count : ∀ p : Port,
    (∑ j : Fin 8, cap (factor j.succ) p) = 2 * (2 + cap allSpokes p) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
  decide +kernel

private theorem row_total (e : Copy n) :
    (∑ j : Fin 8, row j.succ e) = if spare e then 0 else 2 * (2 + initial n e) := by
  rw [← at_zero]
  rcases e with ⟨i,s,b⟩|p
  · simp only [row,use_count,spare,decide_eq_true_eq,show zone s = 0 ↔ s.val = 0 by
      simp only [zone, Fin.ext_iff, Fin.val_zero]; omega]
  · simpa only [row,spare,Bool.false_eq_true,if_false] using cap_count p

private def tally (j : Fin 9) (i : Edge) (z : Fin 3) :=
  use j i z true + use j i z false

private def sign (j : Fin 9) (i : Edge) : ZMod 2 := (tally j i 2 : ZMod 2)

private theorem tally_sign (j : Fin 9) (i : Edge) (z : Fin 3) :
    (tally j i z : ZMod 2) = sign j i := by
  have h : ∀ j i z, tally j i z ≡ tally j i 2 [MOD 2] := by decide +kernel
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (h j i z)

private theorem cap_sign (j : Fin 9) (p : Port) :
    (cap (factor j) p : ZMod 2) + cap (factor j) (rotor (rotor p)) = sign j p.1 := by
  have h : ∀ j p, cap (factor j) p + cap (factor j) (rotor (rotor p)) ≡
      tally j p.1 2 [MOD 2] := by decide +kernel
  rw [← Nat.cast_add]
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (h j p)

private theorem on_rail (f : Fin (n+1) → ZMod 2) :
    (∑ s : Fin n, (f s.castSucc + f s.succ)) = f 0 + f (Fin.last n) := by
  have h := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  rw [sum_add_distrib]
  calc
    _ = (∑ s : Fin n, f s.castSucc) + f (Fin.last n) + (∑ s : Fin n, f s.succ) +
        f (Fin.last n) := by rw [add_right_comm _ (f (Fin.last n)), add_assoc, twice, add_zero]
    _ = _ := by rw [h,add_assoc (f 0),twice,add_zero]

private theorem row_parity (j : Fin 9) (f : Node n → ZMod 2) :
    (∑ e, (row j e : ZMod 2) * (f (graph n e).1 + f (graph n e).2)) = 0 := by
  have h (i : Edge) :
      (∑ a : Fin n × Bool, (row j (.inl (i,a)) : ZMod 2) *
        (f (graph n (.inl (i,a))).1 + f (graph n (.inl (i,a))).2)) =
      sign j i * (f (i,0) + f (i,Fin.last n)) := by
    rw [Fintype.sum_prod_type, ← on_rail (fun s => f (i,s)),mul_sum]
    apply sum_congr rfl
    intro s _
    rw [Fintype.sum_bool]
    simp only [row,graph,← add_mul, ← Nat.cast_add]
    exact congrArg (· * (f (i,s.castSucc) + f (i,s.succ))) (tally_sign j i (zone s))
  have hc : (∑ p, (cap (factor j) p : ZMod 2) * f (tip n (rotor p))) =
      ∑ p, (cap (factor j) (rotor (rotor p)) : ZMod 2) * f (tip n p) := by
    rw [← Equiv.sum_comp rotor (fun p =>
      (cap (factor j) (rotor (rotor p)) : ZMod 2) * f (tip n p))]
    simp only [rotor_three]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [h, show ∀ p, row j (.inr p : Copy n) = cap (factor j) p from fun _ => rfl,
    show ∀ p, graph n (.inr p) = (tip n p,tip n (rotor p)) from fun _ => rfl]
  simp only [mul_add,sum_add_distrib]
  rw [hc,← sum_add_distrib,← sum_add_distrib
    (g := fun p => (cap (factor j) (rotor (rotor p)) : ZMod 2) * f (tip n p))]
  simp only [← add_mul,cap_sign]
  rw [Fintype.sum_prod_type (fun p : Port => sign j p.1 * f (tip n p))]
  simp only [Fintype.sum_bool,tip,Bool.false_eq_true,if_false,if_true]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  rw [add_comm (sign j i * f (i, Fin.last n)),twice]

private theorem row_le (j : Fin 9) (e : Copy n) : row j e ≤ 1 := by
  rcases e with ⟨i,s,b⟩|p
  · simp only [row,use]
    split_ifs <;> decide
  · simp only [row,cap]
    split <;> decide

private theorem row_even (j : Fin 9) :
    EvenState (graph n) (univ.filter fun e => 0 < row j e) := by
  intro f
  rw [sum_filter]
  refine Eq.trans ?_ (row_parity j f)
  apply sum_congr rfl
  intro e _
  have h := row_le j e
  rcases show row j e = 0 ∨ row j e = 1 by omega with he|he <;> simp [he]

private theorem row_degree (j : Fin 9) (v : Node n) : Even (loadDegree (graph n) (row j) v) := by
  apply even_iff_two_dvd.mpr
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [loadDegree,Nat.cast_sum,← row_parity j (fun u => if u = v then 1 else 0)]
  apply sum_congr rfl
  intro e _
  simp [mul_add]

private theorem good_caps : ∀ j p, cap (factor j) p = 0 →
    0 < cap (factor j) (rotor p) ∧ 0 < cap (factor j) (rotor (rotor p)) := by
  decide +kernel

private theorem tips_equal (j : Fin 9) (f : Node n → Bool)
    (hf : ∀ e, 0 < row j e → f (graph n e).1 = f (graph n e).2) (p : Port) :
    f (tip n p) = f (tip n (rotor p)) := by
  have h (q : Port) (hq : 0 < cap (factor j) q) :
      f (tip n q) = f (tip n (rotor q)) := hf (.inr q) hq
  by_cases hp : cap (factor j) p = 0
  · obtain ⟨h₁,h₂⟩ := good_caps j p hp
    simpa only [rotor_three] using ((h _ h₁).trans (h _ h₂)).symm
  · exact h _ (Nat.pos_of_ne_zero hp)

private theorem step_equal (j : Fin 9) (f : Node n → Bool)
    (hf : ∀ e, 0 < row j e → f (graph n e).1 = f (graph n e).2)
    (i : Edge) (s : Fin n) (hs : 0 < tally j i (zone s)) :
    f (i,s.castSucc) = f (i,s.succ) := by
  unfold tally at hs
  rcases Nat.add_pos_iff_pos_or_pos.mp hs with h|h
  · exact hf (.inl (i,s,true)) h
  · exact hf (.inl (i,s,false)) h

/-- Only rails zero and five can have gaps. Two rails cannot cut the Petersen graph. -/
private theorem ends_equal (j : Fin 9) (f : Node n → Bool)
    (hf : ∀ e, 0 < row j e → f (graph n e).1 = f (graph n e).2) :
    ∀ p q, f (tip n p) = f (tip n q) := by
  have ha : ∀ v : Petersen.City, ∃ p : Port, edgeEnd p = v := by decide +kernel
  choose u hu using ha
  have he : ∀ p q : Port, edgeEnd q = edgeEnd p → q = p ∨ q = rotor p ∨ q = rotor (rotor p) :=
    by decide +kernel
  let z (a : Petersen.City) := f (tip n (u a))
  have hx (p : Port) : z (edgeEnd p) = f (tip n p) := by
    unfold z
    rcases he p _ (hu (edgeEnd p)) with h|h|h
    · rw [h]
    · rw [h,← tips_equal j f hf p]
    · rw [h,← tips_equal j f hf (rotor p),← tips_equal j f hf p]
  intro p q
  rw [← hx, ← hx q]
  by_contra hp
  have hcut := end_cut z ⟨_,_,hp⟩
  have hsub : (univ.filter fun i : Edge => z (edgeEnd (i,false)) ≠ z (edgeEnd (i,true))) ⊆
      ({0,5} : Finset Edge) := by
    intro i hi
    by_contra hi'
    have hpos : ∀ j i z, i ∉ ({0,5} : Finset Edge) → 0 < tally j i z := by decide +kernel
    have hrail (a : Fin (n+1)) : f (i,0) = f (i,a) := by
      induction a using Fin.induction with
      | zero => rfl
      | succ s ih => exact ih.trans (step_equal j f hf i s (hpos _ _ _ hi'))
    apply (mem_filter.mp hi).2
    rw [hx,hx]
    exact hrail (Fin.last n)
  exact (by decide : ¬ 3 ≤ ({0,5} : Finset Edge).card) (hcut.trans (card_le_card hsub))

/-- The first interior vertex of spoke 5. -/
def missing (hn : 3 ≤ n) : Node n := (5,⟨1,by omega⟩)

/-- One copy of the first step of rail 0. -/
def excluded (hn : 3 ≤ n) : Copy n := .inl (0,⟨0,by omega⟩,true)

private theorem spare_iff (hn : 3 ≤ n) (e : Copy n) : spare e ↔ e = excluded hn := by
  rcases e with ⟨i,s,b⟩|p
  · simp only [spare,excluded,decide_eq_true_eq,Sum.inl.injEq,Prod.mk.injEq,
      show s = (⟨0,by omega⟩ : Fin n) ↔ s.val = 0 from Fin.ext_iff]
  · simp only [spare,excluded,Bool.false_eq_true,reduceCtorEq]

private theorem row_const (hn : 3 ≤ n) (j : Fin 9) (f : Node n → Bool)
    (hf : ∀ e, 0 < row j e → f (graph n e).1 = f (graph n e).2)
    (v : Node n) (hv : j ≠ 0 ∨ v ≠ missing hn) : f v = f (0,0) := by
  obtain ⟨i,u⟩ := v
  have h₀ : f (i,0) = f (0,0) := ends_equal j f hf (i,false) (0,false)
  have h₂ (a : Fin (n+1)) : 2 ≤ a.val → f (i,a) = f (0,0) := by
    induction a using Fin.reverseInduction with
    | last => exact fun _ => ends_equal j f hf (i,true) (0,false)
    | cast s ih =>
      intro hs
      have ht : ∀ j i, 0 < tally j i 2 := by decide +kernel
      have hz : zone s = 2 := by
        change 2 ≤ s.val at hs
        apply Fin.ext
        exact min_eq_right hs
      exact (step_equal j f hf i s (hz.symm ▸ ht j i)).trans
        (ih (by change 2 ≤ s.val at hs; change 2 ≤ s.val + 1; omega))
  by_cases hu : 2 ≤ u.val
  · exact h₂ u hu
  by_cases hu₀ : u = 0
  · simpa only [hu₀] using h₀
  have hu₁ : u.val = 1 := by
    have : u.val ≠ 0 := fun h => hu₀ (Fin.ext h)
    omega
  have hi : j ≠ 0 ∨ i ≠ 5 := by
    rcases hv with hj|hv
    · exact Or.inl hj
    · right
      intro h
      apply hv
      exact Prod.ext h (Fin.ext hu₁)
  have hpos : ∀ j i, j ≠ 0 ∨ i ≠ 5 → 0 < tally j i 0 ∨ 0 < tally j i 1 := by decide +kernel
  rcases hpos j i hi with h|h
  · let s : Fin n := ⟨0,by omega⟩
    rw [show u = s.succ from Fin.ext hu₁]
    exact (step_equal j f hf i s h).symm.trans h₀
  · let s : Fin n := ⟨1,by omega⟩
    rw [show u = s.castSucc from Fin.ext hu₁]
    exact (step_equal j f hf i s h).trans (h₂ s.succ (le_refl _))

private theorem row_full (hn : 3 ≤ n) (j : Fin 8) : Full (@row n j.succ) := by
  apply (even_load_iff _ loopless _).mpr
  refine ⟨row_degree _,?_⟩
  intro f hf u v
  have hc := row_const hn j.succ f (fun e h => hf e (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact (hc u (.inl (Fin.succ_ne_zero _))).trans (hc v (.inl (Fin.succ_ne_zero _))).symm

theorem initial_omits (hn : 3 ≤ n) (e : Copy n) (he : 0 < initial n e) :
    (graph n e).1 ≠ missing hn ∧ (graph n e).2 ≠ missing hn := by
  rcases e with ⟨i,s,b⟩|p
  · have h : ¬ (i = 5 ∧ s.val < 2) := by
      intro h'
      simp [initial,h'] at he
    simp only [graph, missing, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ,
      Fin.coe_castSucc]
    by_cases hi : i = 5
    · have : 2 ≤ s.val := le_of_not_gt fun hs => h ⟨hi,hs⟩
      omega
    · simp only [Fin.ext_iff] at hi
      tauto
  · simp only [graph,missing, tip, ne_eq, Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> simp [show n ≠ 1 by omega]

/-- The initial set is a valid input for the repair rule. -/
theorem initial_ok (hn : 3 ≤ n) :
    (∀ e, initial n e ≤ 1) ∧ EvenState (graph n) (univ.filter fun e => 0 < initial n e) ∧
      ConnectedExcept (graph n) (univ.filter fun e => 0 < initial n e) {missing hn} ∧
      initial n (excluded hn) = 0 ∧ (graph n (excluded hn)).1 ≠ missing hn ∧
      (graph n (excluded hn)).2 ≠ missing hn := by
  refine ⟨at_zero ▸ row_le 0,at_zero ▸ row_even 0,?_,rfl,?_,?_⟩
  · rw [← at_zero]
    intro f hf u hu v hv
    have h := row_const hn 0 f (fun e he => hf e (mem_filter.mpr ⟨mem_univ _,he⟩))
    exact (h u (.inr (mt mem_singleton.mpr hu))).trans
      (h v (.inr (mt mem_singleton.mpr hv))).symm
  · intro h
    exact (by decide : (0 : Edge) ≠ 5) (congrArg Prod.fst h)
  · intro h
    exact (by decide : (0 : Edge) ≠ 5) (congrArg Prod.fst h)

/-- Eight full sets meet the exact counts without the excluded edge. -/
theorem eight (hn : 3 ≤ n) :
    ∃ w : Fin 8 → Copy n → ℕ, (∀ j, Full (w j)) ∧
      (∀ j e, w j e ≤ 1) ∧
      ∀ e, (∑ j, w j e) = if e = excluded hn then 0 else 2 * (2 + initial n e) := by
  refine ⟨fun j => row j.succ,row_full hn,fun j => row_le j.succ,?_⟩
  intro e
  simp only [row_total,spare_iff hn]

#print axioms initial_omits
#print axioms initial_ok
#print axioms eight

/-- Eight is the minimum with unrestricted multiplicities and access to the excluded copy. -/
theorem minimum_count (hn : 3 ≤ n) :
    IsLeast {m : ℕ | 0 < m ∧ ∃ w : Fin m → Copy n → ℕ, (∀ j, Full (w j)) ∧
      ∀ e, 4 * (∑ j, w j e) ≤ m * (2 + initial n e)} 8 := by
  obtain ⟨w,hf,_,hw⟩ := eight hn
  constructor
  · refine ⟨by decide,w,hf,?_⟩
    intro e
    rw [hw]
    split <;> omega
  · rintro m ⟨hm,u,hu,hb⟩
    by_contra! h
    have hd := denominator hn (m := m) (by omega) u hu hb
    omega

/-- For all real prices, some row meets the budget with the excluded edge at price zero. -/
theorem repair_price (hn : 3 ≤ n) (c : Copy n → ℝ) :
    ∃ w : Copy n → ℕ, Full w ∧ (∀ e, w e ≤ 1) ∧ w (excluded hn) = 0 ∧
      4 * (∑ e, c e * w e) + 2 * c (excluded hn) ≤
        2 * (∑ e, c e) + (∑ e, c e * initial n e) := by
  obtain ⟨w,hf,hb,hw⟩ := eight hn
  have htotal : (∑ j, (4 * (∑ e, c e * w j e) + 2 * c (excluded hn))) =
      ∑ _j : Fin 8, (2 * (∑ e, c e) + (∑ e, c e * initial n e)) := by
    rw [sum_add_distrib,← mul_sum, sum_comm, sum_const, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul,nsmul_eq_mul]
    have he (e : Copy n) : (∑ j, c e * w j e) =
        4 * c e + 2 * (c e * initial n e) - (if e = excluded hn then 4 * c e else 0) := by
      rw [← mul_sum,← Nat.cast_sum,hw]
      split
      · subst e
        rw [initial_ok hn |>.2.2.2.1]
        norm_num
      · push_cast
        ring
    simp_rw [he]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum]
    simp only [sum_ite_eq',mem_univ,if_true]
    push_cast
    ring
  obtain ⟨j,hj,hsmall⟩ := exists_le_of_sum_le univ_nonempty htotal.le
  have he := hw (excluded hn)
  rw [if_pos rfl, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at he
  exact ⟨w j,hf j,hb j,he j hj,hsmall⟩

#print axioms minimum_count
#print axioms repair_price

end
end Petersen.Repair
