import UniformPrices
import EdgePrices
import BiasedColors

/-!
# A repair bound for signed prices

A selected comparison can change alone among the selected comparisons.
This removes its price contribution. Every other vertex costs at most a third
of its maximum positive price.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section
variable {E V I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype I] {g : E → Option V × Option V} {w : E → ℝ} {S : Finset E}
    {C : Option V → (E → Bool) → ℝ} {p : I → ℝ} {x : I → E → Bool}

private theorem signed_fees (hg : Quartic g) (hw : ∀ d, 0 ≤ w d) (o : V)
    {k b : ℕ} (hk : b < k)
    (hs : ∀ f : V → V, (∀ e ∈ S, f (interior g o e).1 = f (interior g o e).2) →
      k * ((univ.image f).card - 1) ≤
        b * (univ.filter fun e => f (interior g o e).1 ≠ f (interior g o e).2).card)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hpair : ∀ e d, e ≠ d → e ∉ star g none →
        (∑ i, p i * (shade (x i e) * shade (x i d))) ≤ 1/9) :
    ∃ H : I → Finset E, (∀ i v j, Connected (interior g v) (color (x i) j ∪ H i)) ∧
      6 * (∑ i, p i * ∑ d ∈ H i, w d) ≤ 6 * (∑ d ∈ S, w d) +
        6 * (1/9 + 8/9*((b : ℝ)/k)) * fee (interior g o) w S := by
  letI : Nonempty V := ⟨o⟩
  have ha := interior_connected hg o
  obtain ⟨F,hf,hb⟩ := shared_connections ha (Nat.zero_lt_of_lt hk) hs
  obtain ⟨q,hq,hz,hm,hcost⟩ := contract_fee ha hw S
  choose H hH hh using fun i => two_fees ha hq (x i)
  refine ⟨H,fun i v j => (hH i j).interior v,?_⟩
  have ht' := trace_fee (p := p) (x := x) ha o hq hk hf
    (fun e => by rw [card_filter]; exact hb e) hz (c := 1/9) (by norm_num) (by norm_num) hp (by
      intro e d hd he _
      have hn : e ∉ star g none := by
        rcases heq : g e with ⟨_|_,_|_⟩ <;> simp [heq,interior,star] at he ⊢
      rw [ht,mul_one]
      exact hpair e d hd hn)
  rw [ht,one_mul,show (1:ℝ)-1/9=8/9 by norm_num] at ht'
  have hle := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (le_trans (hcost (H i))
      (add_le_add (le_trans (hh i) (add_comm _ _).le) le_rfl)) (hp i))
  simp only [mul_add,sum_add_distrib,← sum_mul,ht,one_mul] at hle
  simp only [mul_add,sum_add_distrib] at ht'
  linarith only [hle,ht',mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (1:ℝ)/9 + 8/9*(b/k) by positivity)]

omit [Fintype V] in
private theorem site_rates (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    (hl : ∀ e d, e ≠ d → e ∉ star g none → 4/9 ≤ sep p x e d ∧ sep p x e d ≤ 2/3)
    {v : V} {a b : E} (ha : a ∈ star g (some v)) (hb : b ∈ star g (some v)) (hn : a ≠ b) :
    4/9 ≤ sep p x a b ∧ sep p x a b ≤ 2/3 := by
  by_cases h : a ∈ star g none
  · have hb' : b ∉ star g none := fun hh => hn (card_le_one.mp (hs (some v) none (by simp))
      a (mem_inter.mpr ⟨ha,h⟩) b (mem_inter.mpr ⟨hb,hh⟩))
    have he : sep p x a b = sep p x b a := by
      unfold sep rate
      exact sum_congr rfl fun i _ => by simp [diff,eq_comm]
    rw [he]
    exact hl b a hn.symm hb'
  exact hl _ _ hn h

/-- The prices determine the comparisons before any choice of edges to contract.
For each site outside the selected set, a third of its positive cap suffices. -/
theorem signed_reply (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hc : SixCuts g) (hw : ∀ d, 0 ≤ w d) (hC : ∀ v, StarPrice (star g v) (C v))
    (h0 : C none = fun _ => 0) (o : V) :
    ∃ A B : V → E, (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v) ∧
      ∀ D, FreePairs g D A B → ∀ M : V → ℝ, (∀ v ∉ D, 0 ≤ M v ∧ ∀ x, C (some v) x ≤ M v) →
      ∀ (S : Finset E) (k b : ℕ), b < k →
      (∀ f : V → V, (∀ e ∈ S, f (interior g o e).1 = f (interior g o e).2) →
        k * ((univ.image f).card - 1) ≤
          b * (univ.filter fun e => f (interior g o e).1 ≠ f (interior g o e).2).card) →
      6 * (∑ d ∈ S, w d) + 6 * (1/9 + 8/9*((b : ℝ)/k)) * fee (interior g o) w S +
        (∑ v ∈ Dᶜ, M v) / 3 ≤ ∑ d, w d → PriceReply g none w C := by
  choose A B L hA hB hL hAB hAL _hBL a b ha hb hcap hcost using
    fun v => (hC (some v)).pair_charge
  refine ⟨A,B,fun v => ⟨hA v,hB v,hAB v⟩,?_⟩
  intro D hD M hM S k l hk hd hle
  obtain ⟨r,hr,he⟩ := number_star _ (hg.degree none)
  have hp : Ports g r := ⟨hr,he⟩
  let cost (x : E → Bool) (F : Finset E) :=
    6 * (∑ d ∈ F, w d) + (∑ v : V, C (some v) x) - ∑ d, w d
  obtain ⟨y,hy,hstate,_⟩ := hD.basis hg hp o
  choose X F hX hstate' hconn hmin using fun s =>
    minimum_row (e := r) hg cost s (fun _ => ⟨y s,hy s,hstate s⟩)
  let z := fun j => cost (X j) (F j)
  have hz : PriceBound z := by
    apply (root_tests_of_omit (L := fun u => ∑ i, u i * z i ≤ 0) ?_).bound z
      (fun _ h => h)
    intro s
    obtain ⟨J,hJ,p,x,hp',ht,hx,hroot,hm,hl,hpair⟩ := hD.law h4 hg hc hp o s
    obtain ⟨H,hH,hfee⟩ := signed_fees hg hw o hk hd hp' ht hpair
    let t (v) := if v ∈ Dᶜ then M v / 3 else 0
    change ∑ i, omitState s i * z i ≤ 0
    rw [state_average hroot z]
    apply average_row_bound hp' ht (t := t) (C := fun v => C (some v)) (x := x)
      (H := H) (w := w)
    · have he : ∑ v, t v = (∑ v ∈ Dᶜ, M v) / 3 := by
        simp only [t,← sum_filter,filter_mem_eq_inter,univ_inter,sum_div]
      rw [he]
      exact (add_le_add hfee le_rfl).trans hle
    · intro v
      have h := hcost v p x hp' ht (fun i => hx i _)
      have h₁ := site_rates (hc.simple hg h4) hl (hA v) (hB v) (hAB v)
      have h₂ := site_rates (hc.simple hg h4) hl (hA v) (hL v) (hAL v)
      have h₃ := mul_nonpos_of_nonneg_of_nonpos (hb v)
        (show 3 * sep p x (A v) (L v) - 2 ≤ 0 by linarith only [h₂])
      by_cases hv : v ∈ D
      · rw [hm v hv] at h
        simp only [t,mem_compl,hv,not_true_eq_false,if_false]
        linarith only [h,h₃]
      have h₄ := hcap v _ (hM v hv).1 (hM v hv).2
      have h₅ := mul_le_mul_of_nonneg_left
        (show 2 - 3 * sep p x (A v) (B v) ≤ 2/3 by linarith only [h₁]) (ha v)
      simp only [t,mem_compl,hv,not_false_eq_true,if_true]
      linarith only [h,h₃,h₄,h₅]
    · exact fun i => hmin _ _ _ (hx i) rfl (hH i)
  obtain ⟨P,hP,hout⟩ := prices_of_rows hg hp (w := w) (fun v => hC (some v))
    hX hstate' hconn hz
  refine ⟨P,hP,fun u hu => ?_⟩
  obtain ⟨x,H,hx,hx',hH,hpay⟩ := hout u hu
  exact ⟨x,H,hx,hx',fun j => away_of_interior (hH o j),
    by simpa [Fintype.sum_option,h0] using hpay⟩

#print axioms signed_reply

end
end RailBridge.Paired
