import BypassCircuit
import MarkLinks
import CycleMidpoint.Intersection
import PaidTurns
import CycleMidpoint.DenseSet

/-!
# Circuits after the split at positive pairs

A path between the two halves of a positive pair costs at least
three tenths of the gap. Thus a circuit below this price projects
to a simple circuit. Every turn of that circuit has a positive mark.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u v : V} {d b : E} {A : Finset E}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ δ : ℝ}

variable {n : ℕ} (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card V)
    (hn : Fintype.card V ≤ n + 1) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (h : TestFloor g u r s w (fun y => ∑ t, C t y) δ)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hC : ∀ t, StarPrice (star g t) (C t)) (h0 : C u = fun _ => 0)
    (P : PairCharges g u C) {m : V → Fin 3} (hm : ∀ t j, j ≠ m t → P.a t j ≤ 0)
    (ho : ∀ e ∈ A, e ∉ star g u) (hw : 10 * (∑ e ∈ A, w e) < 3 * δ)
include ih h4 hn hg hl h6 h hr hi hC h0 P hm ho hw

theorem TestFloor.positive_turn {Y : E → Bool} (hy : Parity g Y) (hs : color Y true ⊆ A)
    (hd : d ∈ star g v) (hd' : Y d = true) (hb : b ∈ star g v) (hb' : Y b = false)
    (hbad : ∀ t, t ≠ v → ∀ j : Fin 3, 0 < P.a t j → Y (P.d t 0) = Y (P.d t j.succ)) :
    0 < C v (fun _ => false) + 2 * C v Y := by
  have hroot (e) (he : e ∈ star g u) : Y e = false :=
    Bool.eq_false_iff.mpr fun h => ho _ (hs (mem_filter.mpr ⟨mem_univ _,h⟩)) he
  have hv : v ≠ u := fun h => (by decide : true ≠ false) (hd'.symm.trans (hroot _ (h ▸ hd)))
  have hc := h.turn_remainder ih h4 hn hg hl h6 hr hi hC h0 P (fun t => ⟨m t,hm t⟩)
    hy hroot hv hd hd' hb hb' hbad (L := 0) (.inl rfl)
  have hs' : color Y true \ star g v ⊆ A := sdiff_subset.trans hs
  have ht := sum_le_sum_of_subset_of_nonneg (f := w) hs' (fun e _ _ => h.nonneg e)
  linarith only [hc,ht,hw,le_max_right (w d) (0:ℝ)]

/-- A path between the halves of one positive mark would give a
change of that mark alone. -/
theorem TestFloor.separate_halves (hv : 0 < P.a v (m v)) :
    ¬ Spans (P.links m) (A.image Sum.inl) {Sum.inr v} := by
  intro hh
  obtain ⟨B,hB,he⟩ := hh.even_through (by simp)
  let Z := insert (Sum.inr v : E ⊕ V) B
  let Y d := decide (Sum.inl d ∈ Z)
  obtain ⟨hy,ht⟩ := P.project_links m he
  have hs : color Y true ⊆ A := by
    intro d hd
    have hd' : Sum.inl d ∈ B := by simpa [Y,Z,color] using hd
    simpa using hB hd'
  have hne : Y (P.d v 0) ≠ Y (P.d v (m v).succ) := (ht v hv).mpr (mem_insert_self _ _)
  obtain ⟨_,d,hd,hd',b,hb,hb'⟩ := P.turn_edges hv hne
  refine (not_lt.mpr (P.changed_mark (fun t => ⟨m t,hm t⟩) hy hv hne))
    (h.positive_turn ih h4 hn hg hl h6 hr hi hC h0 P hm ho hw hy hs hd hd' hb hb' ?_)
  intro t htv j hj
  have hjm : j = m t := by_contra fun h => not_lt.mpr (hm t j h) hj
  subst j
  by_contra hne'
  have hm' := (ht t hj).mp hne'
  have hb : Sum.inr t ∈ B := by simpa [htv] using hm'
  simpa using hB hb

theorem TestFloor.project_circuit
    (ha : Circuit (P.split m (univ.filter fun t => P.a t (m t) ≤ 0)) A) :
    Circuit g A := by
  let G := P.split m (univ.filter fun t => P.a t (m t) ≤ 0)
  have hv (t) (ht : (t,true) ∈ vertices G A) : (t,false) ∉ vertices G A := by
    have hp : 0 < P.a t (m t) := by
      by_contra! hh
      rcases mem_union.mp ht with h|h <;> obtain ⟨e,_,he⟩ := mem_image.mp h <;>
        simp only [G,PairCharges.split,Prod.mk.injEq] at he <;>
        simp [he.1,hh] at he
    intro ht'
    apply h.separate_halves ih h4 hn hg hl h6 hr hi hC h0 P hm ho hw hp
    intro z hz e he
    rw [mem_singleton.mp he]
    exact ha.constant z (fun d hd => hz (.inl d) (mem_image_of_mem _ hd)) ht' ht
  let lift (t : V) := (t,decide ((t,true) ∈ vertices G A))
  have hleft (t : V × Bool) (ht : t ∈ vertices G A) : lift t.1 = t := by
    rcases t with ⟨t,_|_⟩
    · simp [lift,show (t,true) ∉ vertices G A from fun h => hv t h ht]
    simp [lift,ht]
  refine ⟨ha.ne,(P.split_even ha.even).1,fun B hB hb he => ha.minimal B hB hb ?_⟩
  intro z
  refine Eq.trans ?_ (he (z ∘ lift))
  refine sum_congr rfl fun e he => ?_
  obtain ⟨h₁,h₂⟩ := ends_mem (g := G) (hB he)
  exact congrArg₂ (· + ·) (congrArg z (hleft _ h₁).symm) (congrArg z (hleft _ h₂).symm)

#print axioms TestFloor.separate_halves
#print axioms TestFloor.project_circuit


omit h hw in
/-- A circuit of price less than three tenths of the gap is
a triangle. Every triangle has positive charge at each turn,
with no upper bound on its price. -/
theorem BalancedTest.split_triangle
    (b : BalancedTest g u r s w (fun y => ∑ a, C a y) ρ p x H)
    (hst : TightStars g {u} C p x)
    (heq : ∀ v j, P.a v j ≠ 0 → sep p x (P.d v 0) (P.d v j.succ) = 2/3)
    (ha : Circuit (P.split m (univ.filter fun t => P.a t (m t) ≤ 0)) A)
    (hcost : A.card = 3 ∨ 10 * (∑ e ∈ A, w e) < 3 * (6 * ρ - 1)) :
    Circuit g A ∧ A.card = 3 ∧ ∀ v ∈ vertices g A,
      0 < P.a v (m v) ∧ 0 < C v (fun _ => false) + 2 * C v (fun e => decide (e ∈ A)) := by
  let Y e := decide (e ∈ A)
  have hY : color Y true = A := by ext; simp [Y,color]
  have hroot (e) (he : e ∈ star g u) : Y e = false := by
    simp [Y,show e ∉ A from fun h => ho e h he]
  obtain ⟨heven,hy,hs⟩ := P.split_even ha.even
  have hsame (t) (j : Fin 3) (hj : 0 < P.a t j) : Y (P.d t 0) = Y (P.d t j.succ) := by
    have he : j = m t := by_contra fun h => not_lt.mpr (hm t j h) hj
    subst j
    simp [Y,hs t (by simpa using hj)]
  have hA : Circuit g A := by
    rcases hcost with h3|hc
    · obtain ⟨X,hX,hc⟩ := contains_circuit ha.ne heven
      have hle := hc.three hl (h6.simple hg h4)
      rw [← hc.card hl,← h3] at hle
      exact eq_of_subset_of_card_le hX hle ▸ hc
    exact b.floor.project_circuit ih h4 hn hg hl h6 hr hi hC h0 P hm ho hc ha
  have h3 : A.card = 3 := by
    rcases hcost with h3|hcost
    · exact h3
    have hlow := hA.three hl (h6.simple hg h4)
    rw [← hA.card hl] at hlow
    by_contra hn'
    have hbig : 3 < A.card := by omega
    obtain ⟨a,ha',hmax⟩ := exists_max_image A w ha.ne
    have hg' := b.circuit_price ih h4 hn hg hl h6 hr hi hC h0 P heq hy hroot hsame hY hA hbig
      (fun e _ => b.prices.1 e) ha' ha' ha' (M := 0)
      (fun _ => b.prices.1 _) (fun _ => b.prices.1 _)
    simp only [mul_zero,add_zero] at hg'
    have hw := sum_nonneg (s := A) (fun e _ => b.prices.1 e)
    have hprod := mul_le_mul_of_nonneg_right b.high.le hw
    rcases (by omega : A.card = 4 ∨ 5 ≤ A.card) with h₄|h₅
    · have hmax' := sum_le_sum hmax
      rw [sum_const,h₄,nsmul_eq_mul] at hmax'
      rw [h₄] at hg'
      norm_num at hg' hmax'
      linarith only [hcost,hg',hprod,hmax',b.high]
    have h5 : (5:ℝ) ≤ A.card := by exact_mod_cast h₅
    have hgap := mul_le_mul_of_nonneg_right h5 (by linarith only [b.high] : 0 ≤ 6 * ρ - 1)
    linarith only [hcost,hg',hprod,hgap,b.prices.1 a,b.high]
  refine ⟨hA,h3,fun v hv => ?_⟩
  obtain ⟨d,e,hne,ht⟩ := card_eq_two.mp (hA.degree hl hv)
  have hd := mem_inter.mp (show d ∈ A ∩ star g v by simp [ht])
  have he := mem_inter.mp (show e ∈ A ∩ star g v by simp [ht])
  obtain ⟨t,htv,he'⟩ : ∃ t, v ≠ t ∧ e ∈ star g t := by
    rcases (star_iff hl).mp he.2 with he|he
    · exact ⟨_,he ▸ hl e,(star_iff hl).mpr (.inr rfl)⟩
    exact ⟨_,he ▸ (hl e).symm,(star_iff hl).mpr (.inl rfl)⟩
  obtain ⟨f,hef,ht'⟩ := next_arm hl hA he.1 he'
  have hf := mem_inter.mp (show f ∈ A ∩ star g t by simp [ht'])
  have hdf : d ≠ f := fun hh => hne (card_le_one.mp (h6.simple hg h4 v t htv)
    d (mem_inter.mpr ⟨hd.2,hh.symm ▸ hf.2⟩) e (mem_inter.mpr ⟨he.2,he'⟩))
  have hF : A = insert d (insert e (insert f ∅)) := by
    symm
    exact eq_of_subset_of_card_le (by simp [insert_subset_iff,hd.1,he.1,hf.1])
      (by simp [h3,hne,hdf,hef])
  have hp := (b.next_turn ih h4 hn hg hl h6 hst hr hi hC h0 P (fun t => ⟨m t,hm t⟩)
    hy hroot (F := ∅) (by rw [sum_empty]; linarith only [b.high]) (by rw [hY,ht])
    (by rw [hY,ht']) hne hef hdf (le_of_eq (hY.trans hF)) (fun t _ => hsame t)).1
  refine ⟨?_,hp⟩
  by_contra! hn
  have hnon (j) : P.a v j ≤ 0 := by
    by_cases hj : j = m v
    · exact hj.symm ▸ hn
    exact hm v j hj
  apply not_le.mpr hp
  have hzero : Parity g (fun _ => false) := fun _ => by simp
  rw [P.read _ _ hzero,P.read _ _ hy,mul_sum,← sum_add_distrib]
  refine sum_nonpos fun j _ => ?_
  simp only [diff,if_true]
  split <;> linarith only [hnon j]

#print axioms BalancedTest.split_triangle

end
end RailBridge.Paired
