import BypassTurn

/-!
# Total price on a circuit that preserves the positive marks

Except on a triangle, each edge of a simple circuit admits a
bypass along the circuit. Each vertex occurs in two such bounds.
The mean cost of the change limits their sum.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t v : V} {e d f : E} {A : Finset E}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ : ℝ}

theorem next_arm (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : Circuit g A) (he : e ∈ A) (ht : e ∈ star g t) :
    ∃ d, e ≠ d ∧ A ∩ star g t = {e,d} := by
  obtain ⟨a,b,hn,hab⟩ := card_eq_two.mp
    (ha.degree hl ((vertex_iff hl).mpr ⟨e,mem_inter.mpr ⟨he,ht⟩⟩))
  have hm := mem_inter.mpr ⟨he,ht⟩
  rw [hab,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact ⟨_,hn,hab⟩
  exact ⟨_,hn.symm,hab.trans (pair_comm _ _)⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem third_end (ha : Circuit g A) (hn : 3 < A.card)
    (he : e ∈ A) (he' : g e = (t,v)) (hd : d ∈ A) (hf : f ∈ A)
    (hed : e ≠ d) (hef : e ≠ f) (hdf : d ≠ f) {i : V}
    (hi : g d = (t,i) ∨ g d = (i,t)) (hj : g f = (v,i) ∨ g f = (i,v)) : False := by
  have hb : EvenState g {e,d,f} := by
    intro z
    rw [sum_insert (by simp [hed,hef]),sum_pair hdf,he']
    have h1 : z (g d).1 + z (g d).2 = z t + z i := by
      rcases hi with h|h <;> simp [h,add_comm]
    have h2 : z (g f).1 + z (g f).2 = z v + z i := by
      rcases hj with h|h <;> simp [h,add_comm]
    rw [h1,h2]
    change z t + z v + (z t + z i + (z v + z i)) = 0
    calc
      _ = (z t + z t) + (z v + z v) + (z i + z i) := by abel
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  have h := ha.minimal _ (by simp [insert_subset_iff,he,hd,hf]) (by simp) hb
  rw [← h,card_insert_of_not_mem (by simp [hed,hef]),card_pair hdf] at hn
  omega

omit [Fintype V] in
theorem Bypass.of_arms (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ t v, t ≠ v → (star g t ∩ star g v).card ≤ 1)
    (hd' : d ∈ star g (g e).1) (hf' : f ∈ star g (g e).2) (hed : e ≠ d) (hef : e ≠ f)
    (htri : ∀ a, a ≠ (g e).1 → a ≠ (g e).2 → d ≠ f →
      (g d = ((g e).1,a) ∨ g d = (a,(g e).1)) →
      (g f = ((g e).2,a) ∨ g f = (a,(g e).2)) → False) :
    ∃ i j, Bypass g (g e).1 (g e).2 e d f i j := by
  have het : e ∈ star g (g e).1 := (star_iff hl).mpr (.inl rfl)
  have hev : e ∈ star g (g e).2 := (star_iff hl).mpr (.inr rfl)
  have htv := hl e
  obtain ⟨i,hi⟩ := other_end_of_star hd'
  obtain ⟨j,hj⟩ := other_end_of_star hf'
  have hu (a) (h₁ : a ∈ star g (g e).1) (h₂ : a ∈ star g (g e).2) : e = a :=
    card_le_one.mp (hs _ _ htv) _ (mem_inter.mpr ⟨het,hev⟩) _ (mem_inter.mpr ⟨h₁,h₂⟩)
  have hiv : i.val ≠ (g e).2 := by
    intro h
    apply hed
    apply hu d hd'
    rcases hi with hi|hi <;> rw [← h,star_iff hl,hi] <;> simp
  have hjt : j.val ≠ (g e).1 := by
    intro h
    apply hef
    refine hu f ?_ hf'
    rcases hj with hj|hj <;> rw [← h,star_iff hl,hj] <;> simp
  have hdf : d ≠ f := fun h => hef (hu f (h ▸ hd') hf')
  refine ⟨⟨i.val,hiv⟩,j,htv,i.property,hjt,?_,hi,hj,?_⟩
  · intro h
    have heq : i.val = j.val := congrArg Subtype.val h
    rw [heq] at hi
    exact htri j.val hjt j.property hdf hi hj
  ext a
  exact ⟨fun h => mem_singleton.mpr (hu a (mem_inter.mp h).1 (mem_inter.mp h).2).symm,
    fun h => (mem_singleton.mp h).symm ▸ mem_inter.mpr ⟨het,hev⟩⟩

theorem Bypass.of_circuit (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ t v, t ≠ v → (star g t ∩ star g v).card ≤ 1)
    (ha : Circuit g A) (hn : 3 < A.card) (he : e ∈ A) :
    ∃ d f i j, Bypass g (g e).1 (g e).2 e d f i j ∧
      A ∩ star g (g e).1 = {e,d} ∧ A ∩ star g (g e).2 = {e,f} := by
  have het : e ∈ star g (g e).1 := (star_iff hl).mpr (.inl rfl)
  have hev : e ∈ star g (g e).2 := (star_iff hl).mpr (.inr rfl)
  obtain ⟨d,hed,ht⟩ := next_arm hl ha he het
  obtain ⟨f,hef,hv⟩ := next_arm hl ha he hev
  obtain ⟨hd,hd'⟩ := mem_inter.mp (show d ∈ A ∩ star g (g e).1 by simp [ht])
  obtain ⟨hf,hf'⟩ := mem_inter.mp (show f ∈ A ∩ star g (g e).2 by simp [hv])
  obtain ⟨i,j,h⟩ := Bypass.of_arms hl hs hd' hf' hed hef
    (fun _ _ _ hdf => third_end ha hn he (Prod.eta _).symm hd hf hed hef hdf)
  exact ⟨d,f,i,j,h,ht,hv⟩


private theorem circuit_sum (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : Circuit g A) (D : V → ℝ) :
    (∑ e ∈ A, (D (g e).1 + D (g e).2)) = 2 * ∑ v ∈ vertices g A, D v := by
  have hs (e : E) (he : e ∈ A) : D (g e).1 + D (g e).2 =
      ∑ v ∈ vertices g A, if e ∈ star g v then D v else 0 := by
    have hv : (vertices g A).filter (fun v => e ∈ star g v) = {(g e).1,(g e).2} := by
      ext v
      have hmem := ends_mem (g := g) he
      simp only [mem_filter, star_iff hl, mem_insert, mem_singleton]
      exact ⟨fun h => h.2.imp Eq.symm Eq.symm, by
        rintro (rfl|rfl)
        · exact ⟨hmem.1,.inl rfl⟩
        exact ⟨hmem.2,.inr rfl⟩⟩
    rw [← sum_filter,hv,sum_pair (hl e)]
  rw [sum_congr rfl hs,sum_comm,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [← sum_filter,filter_mem_eq_inter,sum_const,ha.degree hl hv]
  simp

/-- The price L is a lower bound for the whole circuit. The repair
can omit a and a second edge of price at least M when b and c differ. -/
theorem BalancedTest.circuit_price {n : ℕ} (ih : AtomicPrices n)
    (h4 : 4 ≤ Fintype.card V) (hn : Fintype.card V ≤ n + 1)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (h : BalancedTest g u r s w (fun y => ∑ a, C a y) ρ p x H)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hc : ∀ a, StarPrice (star g a) (C a)) (h0 : C u = fun _ => 0)
    (P : PairCharges g u C)
    (heq : ∀ v k, P.a v k ≠ 0 → sep p x (P.d v 0) (P.d v k.succ) = 2/3)
    {Y : E → Bool} (hy : Parity g Y) (ho : ∀ e ∈ star g u, Y e = false)
    (hs : ∀ v, ∀ k : Fin 3, 0 < P.a v k → Y (P.d v 0) = Y (P.d v k.succ))
    (hY : color Y true = A) (ha : Circuit g A) (hn' : 3 < A.card)
    {L : ℝ} (hL : ∀ e ∈ A, L ≤ w e) {a : E} (ha' : a ∈ A)
    {b c : E} (hb' : b ∈ A) (hc' : c ∈ A) {M : ℝ}
    (hbw : b ≠ a → M ≤ w b) (hcw : c ≠ a → M ≤ w c) :
    A.card * (6 * ρ - 1 + L) + 12 * (w a + sep p x b c * M) ≤ (17 - 12 * ρ) * ∑ e ∈ A, w e := by
  let D v := C v Y - C v (fun _ => false)
  have hmem (e) (he : e ∈ A) : Y e = true := (mem_filter.mp (hY.symm ▸ he : e ∈ color Y true)).2
  have hb (e) (he : e ∈ A) : 3 * (6 * ρ - 1 + L - 5 * w e) ≤ D (g e).1 + D (g e).2 := by
    obtain ⟨d,f,i,j,b,ht,hv⟩ := Bypass.of_circuit hl (h6.simple hg h4) ha hn' he
    have hu (t) (ht : e ∈ star g t) : u ≠ t := fun h => (by decide : true ≠ false)
      ((hmem _ he).symm.trans (ho _ (h.symm ▸ ht)))
    have h' := b.turn_gap P hy (hs _) (hu _ b.middle.2) (hu _ b.middle.1)
      ih h4 hn hg h6 hr hi hc h0 (by rw [hY,ht]) (by rw [hY,hv]) h.floor (hs _)
    have hmin : L ≤ min (w d) (w f) := le_min
      (hL d (mem_inter.mp (show d ∈ A ∩ star g (g e).1 by simp [ht])).1)
      (hL f (mem_inter.mp (show f ∈ A ∩ star g (g e).2 by simp [hv])).1)
    unfold D
    linarith only [h',hmin]
  have hsum := sum_le_sum hb
  rw [circuit_sum hl ha D,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hsum
  have hsub := sum_le_sum_of_subset_of_nonneg (f := D) (subset_univ (vertices g A))
    (fun v _ _ => sub_nonneg.mpr (P.preserved hy (hs v)))
  have hm := h.switch_mean hg hl hi P heq hy ho (hmem _ ha')
    (hmem _ hb') (hmem _ hc') hbw hcw
  rw [hY] at hm
  unfold D at hsub hsum
  linarith only [hsum,hsub,hm]

#print axioms Bypass.of_circuit
#print axioms BalancedTest.circuit_price

end
end RailBridge.Paired
