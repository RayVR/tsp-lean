import ForkReduction
import ForkPair

/-!
# Reduction to a comparison on a graph without proper four-edge cuts

A proper four-edge cut can isolate only the ends of the interior
comparison edge. In that case a parallel edge exists. Contract the
two edges and move the comparison to an exterior edge. One vertex can
then have a weaker price bound.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u l r : V} {f : E}

private theorem six_without_pair (hg : Quartic g) (hlr : l ≠ r)
    (hcut : ∀ S : Finset V, u ∉ S → 2 ≤ S.card → 2 ≤ Sᶜ.card →
      boundary g (fun v => decide (v ∈ S)) = 4 → S.card = 2 ∧ l ∈ S ∧ r ∈ S)
    (hno : ¬ ∃ q ∈ star g l ∩ star g r, q ≠ f) : SixCuts g := by
  have hs (S : Finset V) (ho : u ∉ S) (hS : 2 ≤ S.card) (hT : 2 ≤ Sᶜ.card) :
      6 ≤ boundary g (fun i => decide (i ∈ S)) := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have h4 := hg.cuts (fun j => decide (j ∈ S)) ⟨i,u,by simp [hi,ho]⟩
    obtain ⟨k,hk⟩ := cut_even hg S
    by_contra! hn
    have hb : boundary g (fun i => decide (i ∈ S)) = 4 := by omega
    obtain ⟨hn,hl,hr⟩ := hcut S ho hS hT hb
    have he : S = {l,r} := (eq_of_subset_of_card_le
      (insert_subset hl (singleton_subset_iff.mpr hr)) (by rw [hn,card_pair hlr])).symm
    have hbd : boundary g (fun i => decide (i = l ∨ i = r)) = 4 := by simpa [he] using hb
    have hp := pair_boundary hg hlr
    rw [hbd] at hp
    exact hno (exists_ne_of_one_lt_card (by omega : 1 < (star g l ∩ star g r).card) f)
  intro S hS hT
  by_cases ho : u ∈ S
  · simpa [boundary,jump] using hs Sᶜ (by simp [ho]) hT (by simpa)
  exact hs S ho hS hT

omit [Fintype V] [DecidableEq E] in
private theorem fourth_endpoint {e : E} (hl : l ≠ u) (hr : r ≠ u)
    (he : e ∈ star g u) (hel : e ∉ star g l) (her : e ∉ star g r) :
    ∃ x, x ≠ u ∧ x ≠ l ∧ x ≠ r ∧ e ∈ star g x := by
  rcases hg : g e with ⟨a,b⟩
  simp [star,hg] at he hel her
  by_cases ha : a = u
  · refine ⟨b,?_⟩
    subst a
    simp [star,hg]
    tauto
  have hb : b = u := by tauto
  refine ⟨a,?_⟩
  subst b
  simp [star,hg]
  tauto

private theorem size_of_single (hg : Quartic g) (hl : l ≠ u) (hr : r ≠ u) (hlr : l ≠ r)
    (hno : ¬ ∃ q ∈ star g l ∩ star g r, q ≠ f) : 4 ≤ Fintype.card V := by
  apply le_of_not_gt
  intro h
  have he : ({l,r} : Finset V)ᶜ = {u} := by
    symm
    refine eq_of_subset_of_card_le (by simp [hl.symm,hr.symm]) ?_
    rw [card_compl,card_pair hlr,card_singleton]
    omega
  have hc : boundary g (fun j => decide (j = l ∨ j = r)) = 4 := by
    have hbd : Uniform.border g ({l,r} : Finset V)ᶜ = star g u := by
      rw [he]
      ext e
      simp [star]
    have hb := (congrArg Finset.card hbd).trans (hg.degree u)
    rw [card_border_boundary] at hb
    simp only [boundary,jump,mem_compl,decide_not,Bool.not_inj_iff,mem_insert,mem_singleton] at hb
    exact hb
  have := pair_boundary hg hlr
  exact hno (exists_ne_of_one_lt_card (show 1 < (star g l ∩ star g r).card by omega) f)

/-- If the opposite shore is also a parallel pair, contract it first.
The remaining comparison has a common endpoint with the interior pair. -/
private theorem opposite_test (hg : Quartic g) (hl : l ≠ u) (hr : r ≠ u) (hlr : l ≠ r)
    {q : E} (hne : f ≠ q) (hp : star g l ∩ star g r = {f,q})
    (hn : Fintype.card V ≤ 4) {p : Fin 4 → E}
    (hi : Function.Injective p) (he : univ.image p = star g u) {k : Fin 4}
    (hel : p k ∉ star g l) (her : p k ∉ star g r)
    {w : E → ℝ} {C : V → (E → Bool) → ℝ}
    (hw : ∀ d, 0 ≤ w d) (hu : ∀ d ∈ star g u, w d = 0)
    (hc : ∀ t, StarPrice (star g t) (C t)) (h0 : C u = fun _ => 0)
    (s : Fin 4) (a : ℝ) :
    ∃ i x H, testRows g u p s i x H ∧
      (∑ j, (rowExcess w C (x j) (H j) + a * (2 - 3 * diff (x j (p k)) (x j f)))) ≤ 0 := by
  have he' : p k ∈ star g u := he ▸ mem_image_of_mem p (mem_univ k)
  obtain ⟨v,hv,hvl,hvr,hev⟩ := fourth_endpoint hl hr he' hel her
  have h4 : 4 ≤ Fintype.card V := by
    simpa [hv,hvl,hvr,hlr,hl,hr] using card_le_univ ({v,l,r,u} : Finset V)
  have heq : ({u,v} : Finset V)ᶜ = {l,r} := by
    symm
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff,hl,hr,hvl.symm,hvr.symm]) ?_
    rw [card_compl,card_pair hv.symm,card_pair hlr]
    omega
  have hbd : boundary g (fun j => decide (j ∈ ({u,v} : Finset V)ᶜ)) = 4 := by
    have := pair_boundary hg hlr
    rw [hp,card_pair hne] at this
    simp only [heq,mem_insert,mem_singleton]
    omega
  have hbd' : boundary g (fun j => decide (j = u ∨ j = v)) = 4 := by
    simp only [boundary,jump,mem_compl,decide_not,Bool.not_inj_iff,mem_insert,mem_singleton] at hbd
    exact hbd
  have := pair_boundary hg hv.symm
  obtain ⟨d,hd,hdp⟩ := exists_ne_of_one_lt_card
    (show 1 < (star g u ∩ star g v).card by omega) (p k)
  have hpair := no_extra hg hv.symm (by omega) hdp.symm (mem_inter.mpr ⟨he',hev⟩) hd
  have hfu : f ∉ star g u := outside_pair g hlr ⟨u,hr.symm⟩ hl.symm (by simp [hp])
  obtain ⟨W,Z,t,b,hW,_,hZ,hZ0,ht,hti,hL⟩ :=
    parallel_root_test hg hv.symm hi he k hdp.symm hpair hfu hw hu hc h0 s
      (fun y z => a * (2 - 3 * diff y z))
  let K := merge g hv.symm
  let U : Rest v := ⟨u,hv.symm⟩
  let L : Rest v := ⟨l,hvl.symm⟩
  let R : Rest v := ⟨r,hvr.symm⟩
  have hK : Quartic K := merge_quartic hg hv.symm hdp.symm hpair
  have h3 : Fintype.card (Rest v) = 3 := by
    rw [show Fintype.card (Rest v) = Fintype.card V - 1 by simp [Rest]]
    omega
  have hlu : L ≠ U := fun h => hl (congrArg Subtype.val h)
  have hru : R ≠ U := fun h => hr (congrArg Subtype.val h)
  have hLR : L ≠ R := fun h => hlr (congrArg Subtype.val h)
  have hpp : star K L ∩ star K R = {f,q} := by
    rw [show star K L = star g l from merge_other g hv.symm L hl,
      show star K R = star g r from merge_other g hv.symm R hr,hp]
  have htb : t b ∈ star K U := hti ▸ mem_image_of_mem t (mem_univ b)
  have hj : t b ∈ star K L ∨ t b ∈ star K R := by
    refine by_contra fun h => ?_
    rw [not_or] at h
    obtain ⟨x,hx,hxL,hxR,_⟩ := fourth_endpoint hlu hru htb h.1 h.2
    have h4' : 4 ≤ Fintype.card (Rest v) := by
      simpa [hx,hxL,hxR,hLR,hlu,hru] using card_le_univ ({x,L,R,U} : Finset (Rest v))
    omega
  obtain ⟨i,x,H,hx,hcost⟩ : ∃ i x H, testRows K U t 0 i x H ∧
      (∑ j, (rowExcess W Z (x j) (H j) + a * (2 - 3 * diff (x j (t b)) (x j f)))) ≤ 0 := by
    rcases hj with hj|hj
    · exact adjacent_pair_test hK hLR.symm hru hlu hne ((inter_comm _ _).trans hpp)
        (rooted_pair _ (by simp [Rest,h3])) htb hj hW hZ hZ0 ht hti 0 a
    exact adjacent_pair_test hK hLR hlu hru hne hpp (rooted_pair _ (by simp [Rest,h3]))
      htb hj hW hZ hZ0 ht hti 0 a
  obtain ⟨j,y,D,hy,hle⟩ := hL i x H hx
  exact ⟨j,y,D,hy,le_trans (le_add_of_nonneg_right (by positivity)) (hle.trans hcost)⟩

/-- A single comparison suffices on graphs with no proper four-edge cut.
In the second case the exceptional vertex is incident to the moving edge.
The only relaxed inequality has slack at most three times the lost coefficient. -/
theorem atomic_prices_of_six_comparison {n : ℕ}
    (h : ∀ {Y D : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
      (G : D → Y × Y), 4 ≤ Fintype.card Y → Fintype.card Y < n → Quartic G → SixCuts G →
      ∀ u, AtomicPrices (Fintype.card Y) → RootedPrices G u →
      ∀ w : D → ℝ, (∀ d, 0 ≤ w d) → (∀ d ∈ star G u, w d = 0) →
      ∀ C : Y → (D → Bool) → ℝ, C u = (fun _ => 0) →
      ∀ r, Function.Injective r → univ.image r = star G u → ∀ k s t, t ≠ u →
      r k ∉ star G t → ∀ f ∈ star G t, (∀ j, j ≠ t → StarPrice (star G j) (C j)) →
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      ((γ = 1 ∧ f ∉ star G u ∧ StarPrice (star G t) (C t) ∧
        (s = 0 ∨ ∀ j, r k ∈ star G j → f ∉ star G j)) ∨
        (Fintype.card Y + 1 < n ∧ ∃ p : Fin 4 → D, Function.Injective p ∧
          univ.image p = star G t ∧ p 1 = f ∧ ∃ z : Fin 4 → ℝ,
          z 1 + z 2 + z 3 ≤ 0 ∧ z 0 + 2*z 3 ≤ 0 ∧ z 0 + 2*z 2 ≤ 3*(1-γ) ∧
          ∀ x, C t x = z (cutState (x ∘ p)))) →
      ∃ i x H, testRows G u r s i x H ∧
        (∑ j, (rowExcess w C (x j) (H j) + γ * (2 - 3 * diff (x j (r k)) (x j f)))) ≤ 0) :
    AtomicPrices n := by
  apply atomic_prices_of_comparison
  intro Y D _ _ _ _ G h3 hn hg u l r f hl hr hlr hf hcut hat hp w hw hw0 C hc hu
    p hi he k s hs _
  have hfe : f ∈ star G l ∩ star G r := by simp [star,hf,hlr,hlr.symm]
  have he' : p k ∈ star G u := he ▸ mem_image_of_mem p (mem_univ k)
  by_cases hq : ∃ q ∈ star G l ∩ star G r, q ≠ f
  case neg =>
    have h6 := six_without_pair hg hlr hcut hq
    obtain ⟨t,ht,htp,htf⟩ : ∃ t, t ≠ u ∧ p k ∉ star G t ∧ f ∈ star G t := by
      by_cases hpk : p k ∈ star G l
      · refine ⟨r,hr,fun h' => ?_,(mem_inter.mp hfe).2⟩
        rcases star_inter_ends hlr (mem_inter.mpr ⟨hpk,h'⟩) with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
          simp [star,h1,h2,hl,hr] at he'
      exact ⟨l,hl,hpk,(mem_inter.mp hfe).1⟩
    have hf0 : f ∉ star G u := by simp [star,hf,hl,hr]
    have hs' : s = 0 ∨ ∀ j, p k ∈ star G j → f ∉ star G j :=
      hs.imp (fun hh => hh.1) (fun hh => hh.2.2.1)
    simpa only [one_mul] using h G (size_of_single hg hl hr hlr hq) hn hg h6 u hat hp w hw hw0 C hu p hi he k s t ht htp
      f htf (fun j _ => hc j) 1 zero_le_one le_rfl (.inl ⟨rfl,hf0,hc t,hs'⟩)
  obtain ⟨q,hq,hqf⟩ := hq
  have hpair := no_extra hg hlr h3 hqf.symm hfe hq
  have hm (t v : Y) (h : t ≠ v) (hv : v ≠ u) (hp : star G t ∩ star G v = {f,q}) :
      RootedPrices (merge G h) ⟨u,hv.symm⟩ := by
    haveI : Nontrivial (Rest v) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [show Fintype.card (Rest v) = Fintype.card Y - 1 by simp [Rest]]; omega)
    exact prices_of_atoms hat (by simp [Rest]) (merge_quartic hg h hqf.symm hp) _
  have hrev : star G r ∩ star G l = {f,q} := (inter_comm _ _).trans hpair
  by_cases hel : p k ∈ star G l
  · simpa only [one_mul] using adjacent_pair_test hg hlr.symm hr hl hqf.symm hrev
      (hm r l hlr.symm hl hrev) he' hel hw hc hu hi he s 1
  by_cases her : p k ∈ star G r
  · simpa only [one_mul] using adjacent_pair_test hg hlr hl hr hqf.symm hpair
      (hm l r hlr hr hpair) he' her hw hc hu hi he s 1
  by_cases h4 : Fintype.card Y ≤ 4
  · simpa only [one_mul] using opposite_test hg hl hr hlr hqf.symm hpair h4 hi he
      hel her hw hw0 hc hu s 1
  have move (t v : Y) (ht : t ≠ u) (hv : v ≠ u) (htv : t ≠ v)
      (het : p k ∉ star G t) (hev : p k ∉ star G v)
      (hpair : star G t ∩ star G v = {f,q})
      (hcut : ∀ S : Finset Y, u ∉ S → 2 ≤ S.card → 2 ≤ Sᶜ.card →
        boundary G (fun j => decide (j ∈ S)) = 4 → S.card = 2 ∧ t ∈ S ∧ v ∈ S)
      (a b c d : D) (A B : Fin 4 → ℝ)
      (ha : Side (star G t) f q a b f q) (hb : Side (star G v) f q c d f q)
      (hA : PriceBound A) (hB : PriceBound B)
      (hB23 : B 3 ≤ B 2) (hAB : B 2 - B 3 ≤ A 2 - A 3)
      (hca : ∀ y, Even (∑ j ∈ star G t, (y j : Bool).toNat) →
        C t y = A (cutState (y ∘ ![a,b,f,q])))
      (hcb : ∀ y, Even (∑ j ∈ star G v, (y j : Bool).toNat) →
        C v y = B (cutState (y ∘ ![c,d,f,q]))) :
      ∃ i x H, testRows G u p s i x H ∧
        (∑ j, (rowExcess w C (x j) (H j) + (2 - 3 * diff (x j (p k)) (x j f)))) ≤ 0 := by
    let K := merge G htv
    let U : Rest v := ⟨u,hv.symm⟩
    let T : Rest v := ⟨t,htv⟩
    have hN : Fintype.card (Rest v) = Fintype.card Y - 1 := by simp [Rest]
    have hK : Quartic K := merge_quartic hg htv hqf.symm hpair
    have h6 := pair_six htv hv hK hcut
    have hTU : T ≠ U := fun h => ht (congrArg Subtype.val h)
    have hwU : star K U = star G u := merge_other _ htv U ht.symm
    have hpk : p k ∉ star K T := by
      rw [show star K T = _ from merge_star G htv]
      simp [het,hev]
    obtain ⟨hin,him⟩ := order_side (hK.degree T) (side_join htv hqf.symm hpair ha hb).1
    have hbt : b ∈ star K T := him ▸ mem_image_of_mem ![a,b,c,d] (mem_univ 1)
    have hat' : AtomicPrices (Fintype.card (Rest v)) :=
      fun G h4 hn => hat G h4 (hn.trans (by omega))
    let W (j) := if j ∈ ({f,q} : Finset D) then 0 else w j
    have hW (j) : 0 ≤ W j := by unfold W; split <;> first | exact le_rfl | exact hw j
    have hW0 (j) (hj : j ∈ star K U) : W j = 0 := by simp [W,hw0 _ (hwU ▸ hj)]
    obtain ⟨z,hγ,hγ1,hz1,hz3,hz2,_,hprice⟩ :=
      pair_comparison_prices hA hB hB23 hAB (w f + w q) 1 zero_le_one
    let Z (j : Rest v) (x : D → Bool) := if j.val = t then z (cutState (x ∘ ![a,b,c,d]))
      else C j.val x
    have hz : Z U = fun _ => 0 := by funext y; simp [Z,U,ht.symm,hu]
    have hZ (j : Rest v) (hj : j ≠ T) : StarPrice (star K j) (Z j) := by
      have ht' : j.val ≠ t := fun he => hj (Subtype.ext he)
      rw [show star K j = _ from merge_other _ htv j ht']
      simpa [Z,ht'] using hc j.val
    obtain ⟨i,X,H,hrows,hle⟩ := h K (by omega) (by omega) hK h6 U hat'
      (hm t v htv hv hpair) W hW hW0 Z hz p hi (he.trans hwU.symm) k s T hTU hpk b hbt hZ
      _ hγ hγ1 (.inr ⟨by omega,_,hin,him,rfl,z,hz1,hz3,hz2,fun _ => if_pos rfl⟩)
    obtain ⟨y,J,hy,hle'⟩ := pair_test_lift hg htv ht hv hqf.symm hpair ha hb
      (fun j _ _ => hc j) hca hcb he' hprice he hrows
    exact ⟨i,y,J,hy,le_trans (sum_le_sum fun j _ => by simpa only [one_mul] using hle' j) hle⟩
  obtain ⟨a,b,A,ha,hA,hA23,hca⟩ := ordered_side hg (hc l) (mem_inter.mp hfe).1
    (mem_inter.mp hq).1 hqf.symm
  obtain ⟨c,d,B,hb,hB,hB23,hcb⟩ := ordered_side hg (hc r) (mem_inter.mp hfe).2
    (mem_inter.mp hq).2 hqf.symm
  rcases le_total (B 2 - B 3) (A 2 - A 3) with hab|hab
  · exact move l r hl hr hlr hel her hpair hcut a b c d A B ha hb hA hB hB23 hab hca hcb
  exact move r l hr hl hlr.symm her hel hrev
    (fun S ho hs ht hb => (hcut S ho hs ht hb).imp_right And.symm)
    c d a b B A hb ha hB hA hA23 hab hcb hca

#print axioms atomic_prices_of_six_comparison
end
end RailBridge.Paired
