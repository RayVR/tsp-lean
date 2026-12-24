import FreeTurn
import LevelSupport
import LevelPrices

/-!
# Paid arms on one even set

At the first positive price scale of a pair with exact separation,
some third edge of the set must still have positive price.
This applies to the two arms of any turn with positive coefficient.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E I W : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype I]
    {g : E → V × V} {u v : V} {G : E → W × W} {K : Finset E}
    {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ} {ρ : ℝ}
    {c : (E → Bool) → ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {d e b : E} {Y : E → Bool}

/-- A pair with separation at least two thirds cannot contain all
edges above a price level of an even set, unless this level is empty. -/
theorem BalancedTest.other_paid (h : BalancedTest g u r s w c ρ p x H)
    (hg : ∀ X, Connected G X ↔ Away g u X)
    (hK : EvenState G K) (hd : d ∈ K) (he : e ∈ K) (hne : d ≠ e)
    (hsep : 2/3 ≤ sep p x d e) {l : ℝ} (hl : 0 ≤ l) (hw : l < w d) :
    ∃ f ∈ K, f ≠ d ∧ f ≠ e ∧ l < w f := by
  by_contra! hlow
  let P := univ.filter fun a => l < w a
  have hp (a) : a ∈ P ↔ l < w a := by simp [P]
  have he' : l < w e := by
    by_contra! hle
    obtain ⟨z,hz,hf⟩ := (h.sparse hg).cut (hl.trans_lt hw)
    refine hz (even_spans hK d z ?_ _ hd)
    intro f hmem
    obtain ⟨hfd,hfk⟩ := mem_erase.mp hmem
    apply hf
    by_cases hfe : f = e
    · exact hfe.symm ▸ (hle.trans_lt hw)
    exact (hlow f hfk hfd hfe).trans_lt hw
  refine h.pair_separated hg hl hp ((hp d).mpr hw) ((hp e).mpr he') hne hsep ?_
  intro a ha z hz f hfk
  have hk (i) (hi : i ∈ ({d,e} : Finset E)) : i ∈ K := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  by_cases hfa : f = a
  · exact hfa.symm ▸ hz a (mem_insert_self _ _)
  refine even_spans hK f z ?_ f (hk _ hfk)
  intro i hi
  obtain ⟨hif,hik⟩ := mem_erase.mp hi
  apply hz
  by_cases hia : i = a
  · exact mem_insert.mpr (Or.inl hia)
  refine mem_insert.mpr (Or.inr (mem_compl.mpr fun hhi => ?_))
  simp only [mem_insert,mem_singleton] at ha hfk
  rcases ha with rfl|rfl <;> rcases hfk with rfl|rfl
  · contradiction
  · exact not_lt.mpr (hlow i hik hia hif) ((hp i).mp hhi)
  · exact not_lt.mpr (hlow i hik hif hia) ((hp i).mp hhi)
  contradiction

/-- At a turn at least one incident edge lies outside the even set. -/
theorem Quartic.outside_turn (hg : Quartic g)
    (ht : color Y true ∩ star g v = {d,e}) (hne : d ≠ e) :
    ∃ b ∈ star g v, Y b = false := by
  by_contra! hh
  have hsub : star g v ⊆ color Y true ∩ star g v :=
    fun f h => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa using hh f h⟩,h⟩
  have he := card_le_card hsub
  rw [ht,card_pair hne,hg.degree] at he
  omega

theorem turn_bits {y z : Fin 4 → Bool} (hy : Even (∑ j, (y j).toNat))
    (hz : Even (∑ j, (z j).toNat)) {i j k : Fin 4} (hne : i ≠ j)
    (hi : y i = true) (hj : y j = true) (hk : y k = false) :
    cutState y ≠ 0 ∧ (z i = z j ↔ z 0 = z (cutState y)) := by
  obtain ⟨a,ha⟩ := state_flip (pattern (cutState y)) y (pattern_even _) hy (pattern_state _)
  obtain ⟨b,hb⟩ := state_flip (pattern (cutState z)) z (pattern_even _) hz (pattern_state _)
  have hs : cutState y ≠ 0 := by
    intro h
    have h' := (ha i).trans hi
    have h'' := (ha k).trans hk
    simp [pattern,h] at h' h''
    exact (by decide : true ≠ false) (h'.symm.trans h'')
  have he : pattern (cutState y) i = pattern (cutState y) j := by
    simpa using ((ha i).trans hi).trans ((ha j).trans hj).symm
  have hpat : ∀ s t i j, s ≠ 0 → i ≠ j → pattern s i = pattern s j →
      (pattern t i = pattern t j ↔ pattern t 0 = pattern t s) := by
    unfold pattern
    decide
  refine ⟨hs,?_⟩
  rw [← hb i,← hb j,← hb 0,← hb (cutState y)]
  simpa using hpat _ (cutState z) i j hs hne he

/-- An expensive turn forces exact separation on its two changed arms. -/
theorem TightStars.turn_sep (h : TightStars g {u} C p x) (hx : ∀ i, Parity g (x i))
    (hv : v ≠ u) (hy : Parity g Y)
    (hd : d ∈ star g v) (he : e ∈ star g v) (hb : b ∈ star g v)
    (hne : d ≠ e) (hd' : Y d = true) (he' : Y e = true) (hb' : Y b = false)
    (hc : 0 < C v (fun _ => false) + 2 * C v Y) :
    sep p x d e = 2/3 := by
  obtain ⟨_,q,m,Z,hq,hq',_,_,_,hread,_,_,ht⟩ := h v (by simpa)
  have hp {y} (h : Parity g y) : Even (∑ i, ((y ∘ q) i).toNat) := by
    have hh := h v
    rwa [← hq',sum_image hq.injOn] at hh
  rw [← hq'] at hd he hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  obtain ⟨k,_,rfl⟩ := mem_image.mp hb
  have hij : i ≠ j := fun h => hne (congrArg q h)
  have hbit {z} (hz : Parity g z) :=
    turn_bits (hp hy) (hp hz) hij (i := i) (j := j) (k := k) hd' he' hb'
  rw [hread,hread] at hc
  change 0 < Z 0 + 2 * Z (cutState (Y ∘ q)) at hc
  refine Eq.trans ?_ ((ht _ (hbit hy).1).2 hc.ne')
  unfold sep rate
  refine sum_congr rfl fun a _ => ?_
  have hiff : x a (q i) = x a (q j) ↔ x a (q 0) = x a (q (cutState (Y ∘ q))) := (hbit (hx a)).2
  simp only [diff,hiff]

#print axioms BalancedTest.other_paid
#print axioms TightStars.turn_sep

/-- If the rest of an even set is free, a positive turn coefficient
forces both its arms to be free. -/
theorem BalancedTest.free_arms (h : BalancedTest g u r s w c ρ p x H)
    (hg : ∀ X, Connected G X ↔ Away g u X) (hK : EvenState G (color Y true))
    (hs : TightStars g {u} C p x) (hv : v ≠ u) (hy : Parity g Y)
    (ht : color Y true ∩ star g v = {d,e}) (hne : d ≠ e)
    (hb : b ∈ star g v) (hb' : Y b = false)
    (hc : 0 < C v (fun _ => false) + 2 * C v Y)
    (hf : ∀ f ∉ star g v, Y f = true → w f = 0) : w d = 0 ∧ w e = 0 := by
  have hd := mem_inter.mp (show d ∈ color Y true ∩ star g v by simp [ht])
  have he := mem_inter.mp (show e ∈ color Y true ∩ star g v by simp [ht])
  have hh := hs.turn_sep h.even hv hy hd.2 he.2 hb hne
    (mem_filter.mp hd.1).2 (mem_filter.mp he.1).2 hb' hc
  have hnot (f) (hf' : f ∈ color Y true) (hfd : f ≠ d) (hfe : f ≠ e) (hw : 0 < w f) :
      False := by
    have hfv : f ∉ star g v := fun ha => by
      have := mem_inter.mpr ⟨hf',ha⟩
      simp [ht,hfd,hfe] at this
    exact hw.ne' (hf _ hfv (mem_filter.mp hf').2)
  constructor
  · refine le_antisymm (le_of_not_gt fun hw => ?_) (h.prices.1 _)
    obtain ⟨f,hf',hfd,hfe,hpos⟩ := h.other_paid hg hK hd.1 he.1 hne hh.ge le_rfl hw
    exact hnot f hf' hfd hfe hpos
  refine le_antisymm (le_of_not_gt fun hw => ?_) (h.prices.1 _)
  have hs' : sep p x e d = 2/3 := by simpa only [sep,rate,diff,eq_comm] using hh
  obtain ⟨f,hf',hfe,hfd,hpos⟩ := h.other_paid hg hK he.1 hd.1 hne.symm hs'.ge le_rfl hw
  exact hnot f hf' hfd hfe hpos

section
variable [Fintype W] [DecidableEq W] {A : E → Option W × Option W}
    {D : Option W → (E → Bool) → ℝ} {v : Option W}

omit [DecidableEq E] in
/-- Restrict an even change away from the root to the interior graph. -/
theorem Parity.interior (hy : Parity A Y) (hg : Quartic A)
    (hl : ∀ e, (A e).1 ≠ (A e).2)
    (ho : ∀ f ∈ star A none, Y f = false) (o : W) :
    EvenState (interior A o) (color Y true) := by
  intro z
  refine Eq.trans ?_ (even_color hy hg true (Option.elim' 0 z))
  refine sum_congr rfl fun f hf => ?_
  have hn : f ∉ star A none := fun h => (by decide : true ≠ false)
    (((mem_filter.mp hf).2 : Y f = true).symm.trans (ho _ h))
  have hne := hl f
  cases hA : A f with
  | mk i j =>
    cases i <;> cases j <;> simp [star,hA,RailBridge.Paired.interior] at hn hne ⊢

/-- If the other positive pairs keep their agreement and all other
changed edges are free, both arms are free and the turn costs at least half the gap. -/
theorem BalancedTest.isolated_turn {n : ℕ} (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card (Option W))
    (hn : Fintype.card (Option W) ≤ n + 1) (hg : Quartic A) (hl : ∀ e, (A e).1 ≠ (A e).2)
    (h6 : SixCuts A) (h : BalancedTest A none r s w (fun y => ∑ t, D t y) ρ p x H)
    (hs : TightStars A {none} D p x) (hr : Function.Injective r) (hi : univ.image r = star A none)
    (hC : ∀ t, StarPrice (star A t) (D t)) (h0 : D none = fun _ => 0)
    (P : PairCharges A none D) (hm : ∀ t, ∃ m : Fin 3, ∀ j, j ≠ m → P.a t j ≤ 0)
    (hy : Parity A Y) (ho : ∀ f ∈ star A none, Y f = false)
    (hv : v ≠ none) (ht : color Y true ∩ star A v = {d,e}) (hne : d ≠ e)
    (hf : ∀ f ∉ star A v, Y f = true → w f = 0)
    (hmark : ∀ t, t ≠ v → ∀ j : Fin 3, 0 < P.a t j → Y (P.d t 0) = Y (P.d t j.succ)) :
    w d = 0 ∧ w e = 0 ∧ 3 * (6 * ρ - 1) ≤ D v (fun _ => false) + 2 * D v Y := by
  obtain ⟨o⟩ : Nonempty W := Fintype.card_pos_iff.mp (by rw [Fintype.card_option] at h4; omega)
  obtain ⟨b,hb,hb'⟩ := hg.outside_turn ht hne
  have hd := mem_inter.mp (show d ∈ color Y true ∩ star A v by simp [ht])
  have hp := h.floor.free_turn ih h4 hn hg hl h6 hr hi hC h0 P hm hy ho hv hd.2
    (mem_filter.mp hd.1).2 hb hb' hf hmark
  have hc : 3 * (6 * ρ - 1) ≤ D v (fun _ => false) + 2 * D v Y := by
    linarith only [hp,h.prices.1 d]
  have hz := h.free_arms (G := interior A o) (fun _ => ⟨away_of_interior,fun h => h.interior o⟩)
    (hy.interior hg hl ho o) hs hv hy ht hne hb hb' (by linarith only [hc,h.high]) hf
  exact ⟨hz.1,hz.2,hc⟩

#print axioms BalancedTest.isolated_turn

end

end
end RailBridge.Paired
