import ForkCuts
import ForkComparison
import ForkRootPair

/-!
# A unit comparison with one root edge

The smaller graph already has the ordinary price property. The extra
test only compares one root edge with a disjoint edge. Every proper
four-edge cut isolates the ends of one of these edges.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem StarPrice.scale {S : Finset E} {C : (E → Bool) → ℝ}
    (h : StarPrice S C) {c : ℝ} (hc : 0 ≤ c) : StarPrice S (fun x => c * C x) := by
  obtain ⟨r,hr,he,z,hs,hz⟩ := h
  refine ⟨r,hr,he,fun i => c * z i,⟨?_,?_⟩,fun x => congrArg (c * ·) (hz x)⟩
  · simpa only [mul_add] using mul_nonpos_of_nonneg_of_nonpos hc hs.1
  intro i j hi hj hij
  rcases hs.2 i j hi hj hij with h|h
  · left
    simpa only [mul_add,mul_left_comm c 2] using mul_nonpos_of_nonneg_of_nonpos hc h
  · right
    simpa only [mul_add,mul_left_comm c 2] using mul_nonpos_of_nonneg_of_nonpos hc h

omit [DecidableEq V] [DecidableEq E] in
private theorem scale_excess (w : E → ℝ) (C : V → (E → Bool) → ℝ)
    (x : E → Bool) (H : Finset E) (c : ℝ) :
    rowExcess (fun e => c * w e) (fun v y => c * C v y) x H = c * rowExcess w C x H := by
  simp only [rowExcess,← mul_sum]
  ring

omit [Fintype V] in
private theorem root_free {g : E → Option V × Option V} {w : E → ℝ}
    {o : V} (h : SparseLevels (interior g o) w) (hw : ∀ d, 0 ≤ w d)
    (d : E) (hd : d ∈ star g none) : w d = 0 := by
  apply le_antisymm _ (hw d)
  by_contra! hpos
  obtain ⟨f,hf,_⟩ := h.cut hpos
  rcases he : g d with ⟨_|i,_|j⟩ <;> simp [interior,star,he] at hd hf

private theorem local_comparison {g : E → V × V} {w : E → ℝ} {u v : V}
    {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {e f : E} {s : Fin 4}
    (hp : RootedPrices g u) (hw : ∀ d, 0 ≤ w d)
    (hC : ∀ t, StarPrice (star g t) (C t)) (hu : C u = fun _ => 0)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (hv : v ≠ u)
    (hs : StarPrice (star g v) (fun x => C v x + (2 - 3 * diff (x e) (x f))))
    (hfail : ∀ i x H, testRows g u r s i x H →
      0 < ∑ j, (rowExcess w C (x j) (H j) + (2 - 3 * diff (x j e) (x j f)))) : False := by
  let A (t : V) (x : E → Bool) := C t x + if t = v then 2 - 3 * diff (x e) (x f) else 0
  have hA (t) : StarPrice (star g t) (A t) := by
    by_cases ht : t = v
    · simpa [A,ht] using hs
    simpa [A,ht] using hC t
  obtain ⟨i,x,H,ht,hcost⟩ := test_of_reply hr hi (hp w hw A hA (by simp [A,hu,hv.symm])) s
  apply (not_le.mpr (hfail i x H ht))
  apply le_trans _ hcost
  refine sum_le_sum fun j _ => ?_
  simp only [rowExcess,A,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  linarith

private theorem parallel_gap {g : E → V × V} {w : E → ℝ} {u l r : V}
    {C : V → (E → Bool) → ℝ} {t : Fin 4 → E} {f : E}
    (hp : RootedPrices g u) (hg : Quartic g) (hw : ∀ d, 0 ≤ w d)
    (hC : ∀ j, StarPrice (star g j) (C j)) (hu : C u = fun _ => 0)
    (hl : l ≠ u) (hr : r ≠ u) (hlr : l ≠ r) (hf : g f = (l,r))
    (ht : Function.Injective t) (hi : univ.image t = star g u) (k s : Fin 4)
    (hfail : ∀ i x H, testRows g u t s i x H →
      0 < ∑ j, (rowExcess w C (x j) (H j) + (2 - 3 * diff (x j (t k)) (x j f))))
    (d) (hd : d ≠ f) (hfd : g d = (l,r) ∨ g d = (r,l))
    (A B : ℝ) (hab : ∀ y, Parity g y → y (t k) ≠ y f →
        C l y + C r y ≤ if y f = y d then A else B) :
    3 * (1 + |w f - w d|) < A + 2 * B := by
  have he : t k ∈ star g u := hi ▸ mem_image_of_mem t (mem_univ k)
  have hef : t k ≠ f := by rintro hh; simp [hh,star,hf,hl,hr] at he
  have hed : t k ≠ d := by
    rintro hh
    rcases hfd with h|h <;> simp [hh,star,h,hl,hr] at he
  obtain ⟨i,x,H,hrows,hs,hc⟩ := hp.parallel_test hg hw hC hu hl hr hlr hf hfd hd.symm
    hef hed hab ht hi s
  have ht' := hfail i x H hrows
  simp only [diff,hs,if_false,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at ht'
  linarith only [hc,ht']

/-- The ordinary tests reduce to a unit comparison on a smaller graph.
Every proper four-edge cut isolates the ends of the interior edge f.
Only test zero can require two edges with a common end. -/
theorem atomic_prices_of_comparison {n : ℕ}
    (h : ∀ {Y D : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
      (G : D → Y × Y), 3 ≤ Fintype.card Y → Fintype.card Y < n → Quartic G →
      ∀ (u l r : Y) (f : D), l ≠ u → r ≠ u → l ≠ r → G f = (l,r) →
      (∀ S : Finset Y, u ∉ S → 2 ≤ S.card → 2 ≤ Sᶜ.card →
        boundary G (fun v => decide (v ∈ S)) = 4 → S.card = 2 ∧ l ∈ S ∧ r ∈ S) →
      AtomicPrices (Fintype.card Y) → RootedPrices G u →
      ∀ w : D → ℝ, (∀ d, 0 ≤ w d) → (∀ d ∈ star G u, w d = 0) →
      ∀ C : Y → (D → Bool) → ℝ, (∀ v, StarPrice (star G v) (C v)) → C u = (fun _ => 0) →
      ∀ t, Function.Injective t → univ.image t = star G u → ∀ k s,
      (s = 0 ∧ Fintype.card Y + 1 < n ∧
        (∀ j, t k ∈ star G j → f ∈ star G j →
          ¬ StarPrice (star G j) (fun x => C j x + (2 - 3 * diff (x (t k)) (x f)))) ∨
        4 ≤ Fintype.card Y ∧ (∀ e, (G e).1 ≠ (G e).2) ∧
        (∀ j, t k ∈ star G j → f ∉ star G j) ∧
        (∀ T S, Away G u T → f ∉ T → Away G u (insert f S) →
          (∑ d, w d) < 2 * (∑ d ∈ T, w d) + 4 * (∑ d ∈ S, w d))) →
      (∀ d, d ≠ f → (G d = (l,r) ∨ G d = (r,l)) → ∀ A B : ℝ,
        (∀ y, Parity G y → y (t k) ≠ y f →
          C l y + C r y ≤ if y f = y d then A else B) →
        3 * (1 + |w f - w d|) < A + 2 * B) →
      ∃ i x H, testRows G u t s i x H ∧
        (∑ j, (rowExcess w C (x j) (H j) + (2 - 3 * diff (x j (t k)) (x j f)))) ≤ 0) :
    AtomicPrices n := by
  classical
  apply atomic_prices_of_residual
  intro W B _ _ _ _ G h4 hn hg hl h6 hat w hw C hC hu o hlevels _ _ _ _ hfail
  exfalso
  obtain ⟨r,hr,hi⟩ := number_star _ (hg.degree none)
  obtain ⟨s,hall⟩ := hfail r hr hi
  obtain ⟨d,hd⟩ := arms_of_simple (h6.simple hg h4) hr hi
  let v := (d 0).val
  let u : Rest v := ⟨none,Ne.symm (d 0).property⟩
  obtain ⟨p,a,z,ha,ha0,_,_,_,hcount,hpair⟩ := hall v (d 0).property
  have he0 : p 0 = r 0 ∧ a 0 = u := by
    have hm : r 0 ∈ star G v := (hd.incident 0 (d 0)).mpr rfl
    rw [← ha.image] at hm
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    have ht : a i = u := (ha.incident i u).mp
      (by rw [he]; exact hi ▸ mem_image_of_mem r (mem_univ 0))
    rw [ha0 i ht] at he ht
    exact ⟨he,ht⟩
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp hcount
  obtain ⟨i,hi',hcut⟩ := ha.two_pairings hg hl h6 (mem_filter.mp hj).2.1
    (mem_filter.mp hk).2.1 hjk
  have hel : i ≠ 0 ∧ z 0 + 2 * z i ≤ 0 := by
    rcases mem_insert.mp hi' with rfl|he
    · exact (mem_filter.mp hj).2
    · rw [mem_singleton.mp he]
      exact (mem_filter.mp hk).2
  let b := a ∘ rerank i
  let q := p ∘ rerank i
  let F := smooth G b
  let r' := collapse G v q ∘ r
  have hb : Arms G v q b := ha.reindex (rerank i)
  have h0 : b 0 = u := by simp only [b,Function.comp_apply,rerank_fix hel.1,he0.2]
  have he : r' 0 = .inl false := by
    have hp : q 0 = r 0 := by simp only [q,Function.comp_apply,rerank_fix hel.1,he0.1]
    rw [show r' 0 = collapse G v q (r 0) from rfl,← hp,hb.at_arm]
    rfl
  have hroot : ∀ j, b j = u → j = 0 := rerank_root ha0 hel.1
  have hproper (S : Finset (Rest v)) (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card)
      (hc : boundary F (fun y => decide (y ∈ S)) = 4) :
      (S.card = 2 ∨ Sᶜ.card = 2) ∧
      (b 0 ∈ S ↔ b 1 ∈ S) ∧ (b 2 ∈ S ↔ b 3 ∈ S) ∧ (b 0 ∈ S ↔ b 2 ∉ S) := by
    refine ⟨?_,hb.four_cut hl h6 S hS hSc hc⟩
    by_contra! hn'
    have : 6 ≤ boundary F (fun y => decide (y ∈ S)) := hcut S (by omega) (by omega)
    omega
  obtain ⟨hp,hA,hAB,_,_,hgap⟩ := hpair i hel.1 hel.2
  let A := z 0 + 6 * leastArm a u (w ∘ p) - spare b u (w ∘ q)
  let L := spare b u (w ∘ q) - z i
  change 0 < A at hA
  change A ≤ 2*L at hAB
  let l := (A+L)/3
  have hm : ∀ a b : ℝ, 0 < a → a ≤ 2*b →
      0 < (a+b)/3 ∧ 0 ≤ 3 * min (2*((a+b)/3) - a) (b - (a+b)/3) := by
    intro a b ha hb
    exact ⟨by linarith only [ha,hb],mul_nonneg (by norm_num)
      (le_min (by linarith only [hb]) (by linarith only [hb]))⟩
  obtain ⟨hpos,hmin⟩ := hm A L hA hAB
  change 0 < l at hpos
  let W' := jointCost G b u w q
  let C' := carry G v q C
  let w' (d) := l⁻¹ * W' d
  let c' (v x) := l⁻¹ * C' v x
  have hunit : ∀ i x H, testRows F u r' s i x H →
      0 < ∑ j, (rowExcess w' c' (x j) (H j) +
        (2 - 3 * diff (x j (.inl false)) (x j (.inl true)))) := by
    intro j x H ht
    have hh := mul_pos (inv_pos.mpr hpos) (hmin.trans_lt (hgap j x H ht l hpos.le))
    rw [mul_sum] at hh
    refine hh.trans_le (sum_le_sum fun k _ => ?_)
    unfold w' c'
    rw [scale_excess,mul_add,← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]
  obtain ⟨hi1,hi2,ht,hz⟩ := hb.test_data hl u hr hi hC hu
  have hw' : ∀ d, 0 ≤ w' d := fun d =>
    mul_nonneg (inv_nonneg.mpr hpos.le) (joint_nonneg b u q hw d)
  have hstar : ∀ t, StarPrice (star F t) (c' t) := fun t =>
    (ht t).scale (inv_nonneg.mpr hpos.le)
  have hc0 : c' u = fun _ => 0 := by funext x; simp [c',C',hz]
  have hfree : ∀ d ∈ star F u, w' d = 0 := by
    rintro ((_ | _)|d) hd
    · simp [w',W',jointCost,jointPrice,firstPrice,h0]
    · have h2 : b 2 ≠ u := fun he => absurd (hroot 2 he) (by decide)
      have h3 : b 3 ≠ u := fun he => absurd (hroot 3 he) (by decide)
      simp [F,star,smooth,h2,h3] at hd
    · have hzero := root_free hlevels hw d.val ((keep_star b u d).mp hd)
      simp [w',W',jointCost,jointPrice,hzero]
  have hcost (T S) (hT : Away F u T) (hf : Sum.inl true ∉ T)
      (hS : Away F u (insert (.inl true) S)) :
      (∑ d, w' d) < 2 * (∑ d ∈ T, w' d) + 4 * (∑ d ∈ S, w' d) := by
    by_contra! hle
    obtain ⟨i,x,H,hrows,_,hs⟩ := hb.comparison_test hg hl h6 h4 u hroot hr hi s hstar hc0 hw'
      hT hf hS (m := 0) (by simpa using hle) 1
    exact (not_le.mpr (hunit i x H hrows)) (by simpa using hs)

  have hn' : Fintype.card (Rest v) < n := by
    rw [Fintype.card_option] at hn
    simpa [Rest] using hn
  have hsize : 4 ≤ Fintype.card (Rest v) := by
    simpa using Fintype.card_le_of_injective b hb.simple
  have h2u : b 2 ≠ u := fun he => absurd (hroot 2 he) (by decide)
  have h3u : b 3 ≠ u := fun he => absurd (hroot 3 he) (by decide)
  have h1u : b 1 ≠ u := fun he => absurd (hroot 1 he) (by decide)
  have hqu : Quartic F := hb.quartic hl hg h6
  have hfe : Sum.inl true ∉ star F u := by simp [F,star,smooth,h2u,h3u]
  have he0 : Sum.inl false ∈ star F u ∩ star F (b 1) := by
    simp [F,star,smooth,h0,h1u,h1u.symm]
  by_cases hhas : ∃ d ∈ star F u ∩ star F (b 1), d ≠ Sum.inl false
  · obtain ⟨d,hd,hde⟩ := hhas
    have h0d : r' 0 ≠ d := by rw [he]; exact hde.symm
    have hp' : star F u ∩ star F (b 1) = {r' 0,d} := by
      rw [he]
      exact no_extra hqu h1u.symm (by omega) hde.symm he0 hd
    let K := merge F h1u.symm
    let t : Rest (b 1) := ⟨u,h1u.symm⟩
    let L := fold h1u.symm (b 2)
    let R := fold h1u.symm (b 3)
    have hL : L = ⟨b 2,hb.simple.ne (by decide)⟩ := by simp [L,fold,hb.simple.eq_iff]
    have hR : R = ⟨b 3,hb.simple.ne (by decide)⟩ := by simp [R,fold,hb.simple.eq_iff]
    have hLt : L ≠ t := fun hh => h2u (congrArg Subtype.val (hL.symm.trans hh))
    have hRt : R ≠ t := fun hh => h3u (congrArg Subtype.val (hR.symm.trans hh))
    have hLR : L ≠ R := fun hh => hb.simple.ne (by decide : (2 : Fin 4) ≠ 3)
      (congrArg Subtype.val ((hL.symm.trans hh).trans hR))
    have hK : Quartic K := merge_quartic hqu h1u.symm h0d hp'
    have hN : Fintype.card (Rest (b 1)) = Fintype.card (Rest v) - 1 := by simp [Rest]
    have hP : RootedPrices K t := by
      haveI : Nontrivial (Rest (b 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact prices_of_atoms hat (by simp [Rest]) hK t
    have hcut (S : Finset (Rest (b 1))) (ht : t ∉ S) (hs : 2 ≤ S.card) (ht' : 2 ≤ Sᶜ.card)
        (hc : boundary K (fun v => decide (v ∈ S)) = 4) :
        S.card = 2 ∧ L ∈ S ∧ R ∈ S :=
      merge_four h1u.symm (a := b 2) (b := b 3) (g := F) (by rw [← h0]; exact hproper)
        S ht hs ht' hc
    obtain ⟨P,Z,q,k,hP',hP0,hZ,hZ0,hq,hq',hlift⟩ :=
      parallel_root_test (r := r') hqu h1u.symm hi1 hi2 0 h0d hp' hfe hw' hfree hstar hc0
        s (fun a b => 2 - 3 * diff a b)
    have hfailed (i x H) (ht : testRows K t q 0 i x H) :
        0 < ∑ l, (rowExcess P Z (x l) (H l) + (2 - 3 * diff (x l (q k)) (x l (.inl true)))) := by
      obtain ⟨l,y,D,ht',hle⟩ := hlift i x H ht
      rw [he] at hle
      exact lt_of_lt_of_le (hunit l y D ht')
        ((le_add_of_nonneg_right (by positivity)).trans hle)
    have hlocal (j) (_ : q k ∈ star K j) (hf : Sum.inl true ∈ star K j)
        (hs : StarPrice (star K j) (fun x => Z j x + (2 - 3 * diff (x (q k)) (x (.inl true))))) :
        False := by
      have hjt : j ≠ t := by rintro rfl; simp [star,show K (.inl true) = (L,R) from rfl,hLt,hRt] at hf
      exact local_comparison hP hP' hZ hZ0 hq hq' hjt hs hfailed
    have hat' : AtomicPrices (Fintype.card (Rest (b 1))) :=
      fun G h4 hn => hat G h4 (hn.trans (by simp [Rest]))
    obtain ⟨i,x,H,ht,hs⟩ := h K (by omega) (by omega) hK t L R (.inl true)
      hLt hRt hLR rfl hcut hat' hP P hP' hP0 Z hZ hZ0 q hq hq' k 0
      (.inl ⟨rfl,by omega,hlocal⟩)
      (parallel_gap hP hK hP' hZ hZ0 hLt hRt hLR rfl hq hq' k 0 hfailed)
    exact (not_le.mpr (hfailed i x H ht)) hs
  have hcut' (S : Finset (Rest v)) (ht : u ∉ S) (hs : 2 ≤ S.card) (ht' : 2 ≤ Sᶜ.card)
      (hc : boundary F (fun v => decide (v ∈ S)) = 4) :
      S.card = 2 ∧ b 2 ∈ S ∧ b 3 ∈ S := by
    obtain ⟨hsize,h01,h23,h02⟩ := hproper S hs ht' hc
    rw [h0] at h01 h02
    have hb2 : b 2 ∈ S := by_contra fun h => ht (h02.mpr h)
    refine ⟨hsize.resolve_right ?_,hb2,h23.mp hb2⟩
    intro hsc
    have hS : Sᶜ = {u,b 1} := by
      symm
      refine eq_of_subset_of_card_le ?_ (by rw [hsc,card_pair h1u.symm])
      exact insert_subset (mem_compl.mpr ht)
        (singleton_subset_iff.mpr (mem_compl.mpr (mt h01.mpr ht)))
    have hbd : boundary F (fun v => decide (v = u ∨ v = b 1)) = 4 := by
      simpa [boundary,jump,hS] using (show boundary F (fun v => decide (v ∈ Sᶜ)) = 4 by
        simpa [boundary,jump] using hc)
    have hp := pair_boundary hqu h1u.symm
    rw [hbd] at hp
    have hcount : 1 < (star F u ∩ star F (b 1)).card := by omega
    exact hhas (exists_ne_of_one_lt_card hcount (.inl false))
  have hs' : ∀ j, r' 0 ∈ star F j → Sum.inl true ∉ star F j := by
    rw [he]
    intro j hj
    have hmatch : b 0 = j ∨ b 1 = j := by
      by_cases h : b 0 = j
      · exact .inl h
      exact .inr (by simpa [star,F,smooth,h] using hj)
    rcases hmatch with rfl|rfl <;> simp [star,F,smooth,hb.simple.eq_iff]
  obtain ⟨i,x,H,hrows,hs⟩ := h F (by omega) hn' hqu u (b 2) (b 3) (.inl true)
    h2u h3u (hb.simple.ne (by decide)) rfl hcut'
    (by rw [show Fintype.card (Rest v) = Fintype.card W by simp [Rest]]; exact hat) hp
    w' hw' hfree c' hstar hc0 r' hi1 hi2 0 s
    (.inr ⟨hsize,hb.loopless hl,hs',hcost⟩)
    (parallel_gap (t := r') hp hqu hw' hstar hc0 h2u h3u (hb.simple.ne (by decide)) rfl hi1 hi2 0 s
      (by rw [he]; exact hunit))
  rw [he] at hs
  exact (not_le.mpr (hunit i x H hrows)) hs

#print axioms atomic_prices_of_comparison
end
end RailBridge.Paired
