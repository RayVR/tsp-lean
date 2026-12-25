import ForkPairPrices
import ForkSwitch

/-!
# A single comparison on a pair of interior parallel edges

Replace the pair by a vertex. The reference edge at the root keeps its
color. The other end of the comparison moves to one edge at the new
vertex. Both colors use the cheaper parallel edge for a repair when
the two parallel edges have the same color.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v t : V} {w : E → ℝ} {C : V → (E → Bool) → ℝ}
    {a b c d f q e : E} {r : Fin 4 → E} {A B : Fin 4 → ℝ}

omit [Fintype V] [DecidableEq E] in
private theorem pair_fold_value (h : t ≠ v) (z : V → Bool) (hval : z t = z v) (x : V) :
    z (fold h x).val = z x := by
  by_cases he : x = v <;> simp [fold,he,hval]

omit [Fintype V] in
private theorem away_pair_lift (h : t ≠ v) (ht : t ≠ u) (hv : v ≠ u)
    {X D S : Finset E} (hpair : star g t ∩ star g v = S)
    (ha : Away (merge g h) ⟨u,hv.symm⟩ X)
    (hx : ∀ i ∈ X, i ∉ S → i ∈ D) (hd : ∃ j ∈ S, j ∈ D) : Away g u D := by
  intro z hz i j hi hj
  obtain ⟨d,hs,hd⟩ := hd
  have he (e) (he : e ∈ S) : ((g e).1 = t ∧ (g e).2 = v) ∨ ((g e).1 = v ∧ (g e).2 = t) :=
    star_inter_ends h (hpair.symm ▸ he)
  have htv : z t = z v := by
    rcases he d hs with ⟨h1,h2⟩|⟨h1,h2⟩
    · simpa only [h1,h2] using hz d hd (by rwa [h1]) (by rwa [h2])
    simpa only [h1,h2] using (hz d hd (by rwa [h1]) (by rwa [h2])).symm
  have hne (a : V) (ha : a ≠ u) : fold h a ≠ ⟨u,hv.symm⟩ := by
    by_cases he : a = v <;> simp [fold,he,ht,ha,Subtype.ext_iff]
  rw [← pair_fold_value h z htv i,← pair_fold_value h z htv j]
  refine ha (fun x => z x.val) ?_ _ _ (hne _ hi) (hne _ hj)
  intro e hed h1 h2
  simp only [merge,pair_fold_value h z htv]
  by_cases hs : e ∈ S
  · rcases he e hs with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2,htv]
  apply hz e (hx e hed hs)
  · intro he
    exact h1 (by simp [merge,fold,he,hv.symm])
  intro he
  exact h2 (by simp [merge,fold,he,hv.symm])

omit [Fintype V] in
/-- Read the two split prices across the parallel pair in decreasing order. -/
theorem ordered_side (hg : Quartic g) (hc : StarPrice (star g t) (C t))
    (hf : f ∈ star g t) (hq : q ∈ star g t) (hne : f ≠ q) :
    ∃ a b A, Side (star g t) f q a b f q ∧ PriceBound A ∧ A 3 ≤ A 2 ∧
      ∀ y, Even (∑ j ∈ star g t, (y j : Bool).toNat) →
        C t y = A (cutState (y ∘ ![a,b,f,q])) := by
  obtain ⟨a,b,ha⟩ := choose_side (hg.degree t) hne hf hq hf hq hne
  obtain ⟨hi,hs⟩ := order_side (hg.degree t) ha.edges
  obtain ⟨A,hA,he⟩ := hc.read hi hs
  rcases le_total (A 3) (A 2) with h|h
  · exact ⟨a,b,A,ha,hA,h,he⟩
  let π := Equiv.swap (0:Fin 4) 1
  have hp : (![a,b,f,q] : Fin 4 → E) ∘ π = ![b,a,f,q] := by
    funext i
    fin_cases i <;> simp [π,Equiv.swap_apply_def]
  have hs' : Side (star g t) f q b a f q :=
    ⟨by rw [ha.edges,insert_comm],ha.ab.symm,ha.br,ha.bs,ha.ar,ha.as',.inr (.inl rfl)⟩
  refine ⟨b,a,A ∘ permState π,hs',hA.permute π,?_,?_⟩
  · rw [Function.comp_apply,Function.comp_apply,
      show permState π 3 = 2 by decide,show permState π 2 = 3 by decide]
    exact h
  intro y hy
  rw [he _ hy,Function.comp_apply]
  obtain ⟨hi',he'⟩ := order_side (hg.degree t) hs'.edges
  rw [← he',sum_image hi'.injOn] at hy
  rw [permState_eq π (y ∘ ![b,a,f,q]) hy,← hp]
  exact congrArg (fun a => A (cutState a)) (funext fun i =>
    congrArg (y ∘ ![a,b,f,q]) (Equiv.swap_apply_self 0 1 i).symm)

#print axioms ordered_side

/-- A local bound for both parallel edge colors pays for the lift of a triple.
Only the prices outside the two ends need to be admissible in this step. -/
theorem pair_test_lift (hg : Quartic g) (h : t ≠ v) (ht : t ≠ u) (hv : v ≠ u)
    (hne : f ≠ q) (hpair : star g t ∩ star g v = {f,q})
    (ha : Side (star g t) f q a b f q) (hb : Side (star g v) f q c d f q)
    (hC : ∀ i, i ≠ t → i ≠ v → StarPrice (star g i) (C i))
    (htc : ∀ y, Even (∑ j ∈ star g t, (y j : Bool).toNat) →
      C t y = A (cutState (y ∘ ![a,b,f,q])))
    (hvc : ∀ y, Even (∑ j ∈ star g v, (y j : Bool).toNat) →
      C v y = B (cutState (y ∘ ![c,d,f,q])))
    {z : Fin 4 → ℝ} {lam γ : ℝ} (he : e ∈ star g u)
    (hprice : ∀ p : Fin 4 → Bool, Even (∑ k, (p k).toNat) → ∀ x : Bool,
      ∃ i j : Bool, Even ((p 0).toNat + (p 1).toNat + i.toNat + j.toNat) ∧
        Even ((p 2).toNat + (p 3).toNat + i.toNat + j.toNat) ∧
        (if i = j then 3*(w f + w q) else 0) + A (cutState ![p 0,p 1,i,j]) +
          B (cutState ![p 2,p 3,i,j]) + lam * (2 - 3 * diff x i) ≤
        w f + w q + z (cutState p) + γ * (2 - 3 * diff x (p 1)))
    (hi : univ.image r = star g u) {s k : Fin 4}
    {X : Fin 3 → E → Bool} {H : Fin 3 → Finset E}
    (hrows : testRows (merge g h) ⟨u,hv.symm⟩ r s k X H) :
    let W (j) := if j ∈ ({f,q} : Finset E) then 0 else w j
    let D (j : Rest v) (x : E → Bool) := if j.val = t then z (cutState (x ∘ ![a,b,c,d]))
      else C j.val x
    ∃ Y J, testRows g u r s k Y J ∧
      ∀ i, rowExcess w C (Y i) (J i) + lam * (2 - 3 * diff (Y i e) (Y i f)) ≤
        rowExcess W D (X i) (H i) + γ * (2 - 3 * diff (X i e) (X i b)) := by
  intro W D
  let K : Finset E := {f,q}
  let o : Rest v := ⟨t,h⟩
  let U : Rest v := ⟨u,hv.symm⟩
  let p := ![a,b,c,d]
  have hK : star g t ∩ star g v = K := hpair
  have hf : f ∈ star g t ∩ star g v := by simp [hpair]
  have hq : q ∈ star g t ∩ star g v := by simp [hpair]
  have hg' := merge_quartic hg h hne hpair
  obtain ⟨hp,hp'⟩ := order_side (hg'.degree o) (side_join h hne hpair ha hb).1
  have hpar (i) : Even (∑ j, ((X i ∘ p) j).toNat) := by
    have hh := hrows.2.1 i o
    rwa [← hp',sum_image hp.injOn] at hh
  choose m n h1 h2 hfee using fun i => hprice (X i ∘ p) (hpar i) (X i e)
  let Y (i) (j) := if j = f then m i else if j = q then n i else X i j
  have hYf (i) : Y i f = m i := if_pos rfl
  have hYq (i) : Y i q = n i := by simp [Y,hne.symm]
  have hYo (i j) (hj : j ≠ f) (hj' : j ≠ q) : Y i j = X i j := by simp [Y,hj,hj']
  have hout (i) (j : Rest v) (hj : j.val ≠ t) (k) (hk : k ∈ star g j.val) : Y i k = X i k :=
    hYo i k (fun h' => outside_pair g h j hj hf (h' ▸ hk))
      (fun h' => outside_pair g h j hj hq (h' ▸ hk))
  have hyt (i) : Y i ∘ ![a,b,f,q] = ![(X i ∘ p) 0,(X i ∘ p) 1,m i,n i] := by
    funext j
    fin_cases j
    · exact hYo i a ha.ar ha.as'
    · exact hYo i b ha.br ha.bs
    · exact hYf i
    exact hYq i
  have hyv (i) : Y i ∘ ![c,d,f,q] = ![(X i ∘ p) 2,(X i ∘ p) 3,m i,n i] := by
    funext j
    fin_cases j
    · exact hYo i c hb.ar hb.as'
    · exact hYo i d hb.br hb.bs
    · exact hYf i
    exact hYq i
  have hy (i) : Parity g (Y i) := by
    intro l
    by_cases he : l = t
    · obtain ⟨ha,he'⟩ := order_side (hg.degree t) ha.edges
      rw [he,← he',sum_image ha.injOn]
      change Even (∑ j, ((Y i ∘ ![a,b,f,q]) j).toNat)
      rw [hyt,Fin.sum_univ_four]
      exact h1 i
    by_cases hv : l = v
    · obtain ⟨hb,he'⟩ := order_side (hg.degree v) hb.edges
      rw [hv,← he',sum_image hb.injOn]
      change Even (∑ j, ((Y i ∘ ![c,d,f,q]) j).toNat)
      rw [hyv,Fin.sum_univ_four]
      exact h2 i
    have hh := hrows.2.1 i ⟨l,hv⟩
    rw [merge_other g h _ he] at hh
    rwa [sum_congr rfl (fun d hd => congrArg Bool.toNat (hout i ⟨l,hv⟩ he d hd))]
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ K, 2*w j ≤ w f + w q := by
    rcases le_total (w f) (w q) with h|h
    · exact ⟨f,by simp [K],by linarith⟩
    exact ⟨q,by simp [K],by linarith⟩
  let J (i) := if m i = n i then insert j (H i \ K) else H i \ K
  have hcon (i) (B : Bool) : Away g u (color (Y i) B ∪ J i) := by
    apply away_pair_lift h ht hv hK (hrows.2.2.1 i B)
    · intro d hd hd'
      rcases mem_union.mp hd with hd|hd
      · have ho := hYo i d (fun h => hd' (by simp [K,h])) (fun h => hd' (by simp [K,h]))
        exact mem_union_left _ (by simpa [color,ho] using hd)
      apply mem_union_right
      unfold J
      split
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hd,hd'⟩)
      exact mem_sdiff.mpr ⟨hd,hd'⟩
    by_cases hmn : m i = n i
    · exact ⟨j,hj,mem_union_right _ (by simp [J,hmn])⟩
    rcases (by decide : ∀ a b c : Bool, a ≠ b → a = c ∨ b = c) _ _ B hmn with hh|hh
    · exact ⟨f,by simp [K],mem_union_left _ (by simp [color,hYf,hh])⟩
    exact ⟨q,by simp [K],mem_union_left _ (by simp [color,hYq,hh])⟩
  have hroot (i) : Y i ∘ r = X i ∘ r := funext fun j =>
    hout i U ht.symm _ (hi ▸ mem_image_of_mem r (mem_univ j))
  refine ⟨Y,J,⟨hrows.1,hy,hcon,fun i => by rw [hroot]; exact hrows.2.2.2 _⟩,?_⟩
  intro i
  have hH : 6 * (∑ d ∈ J i, w d) ≤ 6 * (∑ d ∈ H i, W d) +
      if m i = n i then 3 * (w f + w q) else 0 := by
    unfold J W
    rw [edge_costs]
    split
    · rw [sum_insert (fun h => (mem_sdiff.mp h).2 hj)]
      change 6 * (w j + ∑ d ∈ H i \ K, w d) ≤ 6 * (∑ d ∈ H i \ K, w d) + _
      linarith only [hj']
    simp [K]
  have htotal : (∑ d, W d) + (w f + w q) = ∑ d, w d := by
    unfold W
    rw [edge_costs,← sum_pair hne,sum_sdiff (subset_univ K)]
  have hvertex : (∑ l, C l (Y i)) + z (cutState (X i ∘ p)) =
      (∑ l, D l (X i)) + (C t (Y i) + C v (Y i)) := by
    rw [rest_sum v,← sum_erase_add _ _ (mem_univ o),
      ← sum_erase_add _ (fun l => D l (X i)) (mem_univ o)]
    have hrest : ∑ l ∈ univ.erase o, C l.val (Y i) = ∑ l ∈ univ.erase o, D l (X i) := by
      refine sum_congr rfl fun l hl => ?_
      have hne : l.val ≠ t := fun h' => (mem_erase.mp hl).1 (Subtype.ext h')
      simp only [D,if_neg hne]
      exact (hC _ hne l.property).congr (hout i l hne)
    rw [hrest,show D o (X i) = z (cutState (X i ∘ p)) from if_pos rfl]
    change _ + C t (Y i) + _ + _ = _
    ring
  rw [htc _ (hy i _),hvc _ (hy i _),hyt,hyv] at hvertex
  have hc := hfee i
  change _ ≤ w f + w q + z (cutState (X i ∘ p)) + γ * (2 - 3 * diff (X i e) (X i b)) at hc
  rw [hYf,hout i U ht.symm e he]
  unfold rowExcess
  linarith only [hH,htotal,hvertex,hc]

#print axioms pair_test_lift

omit [DecidableEq E] in
/-- A proper four-edge cut of the contraction has a proper lift.
It cannot isolate the original pair. -/
theorem pair_six (h : t ≠ v) (hv : v ≠ u) (hg : Quartic (merge g h))
    (hc : ∀ S : Finset V, u ∉ S → 2 ≤ S.card → 2 ≤ Sᶜ.card →
      boundary g (fun i => decide (i ∈ S)) = 4 → S.card = 2 ∧ t ∈ S ∧ v ∈ S) :
    SixCuts (merge g h) := by
  have hs (S : Finset (Rest v)) (ho : (⟨u,hv.symm⟩ : Rest v) ∉ S)
      (hS : 2 ≤ S.card) (hT : 2 ≤ Sᶜ.card) :
      6 ≤ boundary (merge g h) (fun i => decide (i ∈ S)) := by
    let T := univ.filter fun i => fold h i ∈ S
    have hmem (x) : x ∈ T ↔ fold h x ∈ S := by simp [T]
    have hcard (R : Finset (Rest v)) (B : Finset V) (hm : ∀ x, x ∈ B ↔ fold h x ∈ R) :
        R.image Subtype.val ⊆ B := by
      rintro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      rw [hm]
      simpa [fold,x.property] using hx
    have ha := hcard S T hmem
    have hb := hcard Sᶜ Tᶜ (by simp [hmem])
    have hl := card_le_card ha
    have hr := card_le_card hb
    rw [card_image_of_injective _ Subtype.val_injective] at hl hr
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have h4 := hg.cuts (fun j => decide (j ∈ S)) ⟨i,⟨u,hv.symm⟩,by simp [hi,ho]⟩
    obtain ⟨k,hk⟩ := cut_even hg S
    by_contra! hn
    have h4' : boundary (merge g h) (fun i => decide (i ∈ S)) = 4 := by omega
    obtain ⟨hsize,_,hvT⟩ := hc T (by simp [hmem,fold,hv.symm,ho]) (by omega) (by omega)
      (by simpa only [boundary,hmem,merge] using h4')
    have hlt := card_le_card (insert_subset hvT ha)
    have hnot : v ∉ S.image Subtype.val := fun h' => by
      obtain ⟨x,_,hx⟩ := mem_image.mp h'
      exact x.property hx
    rw [card_insert_of_not_mem hnot,card_image_of_injective _ Subtype.val_injective] at hlt
    omega
  intro S hS hT
  by_cases ho : (⟨u,hv.symm⟩ : Rest v) ∈ S
  · simpa [boundary,jump] using hs Sᶜ (by simp [ho]) hT (by simpa)
  exact hs S ho hS hT

#print axioms pair_six

/-- An incident comparison on the parallel pair always passes.
Put the extra price at the common endpoint. It has zero split sum. -/
theorem adjacent_pair_test (hg : Quartic g) (h : t ≠ v) (ht : t ≠ u) (hv : v ≠ u)
    (hne : f ≠ q) (hpair : star g t ∩ star g v = {f,q})
    (hp : RootedPrices (merge g h) ⟨u,hv.symm⟩)
    (he : e ∈ star g u) (hev : e ∈ star g v)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ i, StarPrice (star g i) (C i)) (hu : C u = fun _ => 0)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (s : Fin 4) (lam : ℝ) :
    ∃ i x H, testRows g u r s i x H ∧
      (∑ j, (rowExcess w C (x j) (H j) + lam * (2 - 3 * diff (x j e) (x j f)))) ≤ 0 := by
  have hf : f ∈ star g t ∩ star g v := by simp [hpair]
  have hq : q ∈ star g t ∩ star g v := by simp [hpair]
  have hef : e ≠ f := fun h' => outside_pair g h ⟨u,hv.symm⟩ ht.symm hf (h' ▸ he)
  have heq : e ≠ q := fun h' => outside_pair g h ⟨u,hv.symm⟩ ht.symm hq (h' ▸ he)
  obtain ⟨a,b,ha⟩ := choose_side (hg.degree t) hne (mem_inter.mp hf).1 (mem_inter.mp hq).1
    (mem_inter.mp hf).1 (mem_inter.mp hq).1 hne
  obtain ⟨c,d,hc⟩ := choose_side (hg.degree v) hne (mem_inter.mp hf).2 (mem_inter.mp hq).2
    (mem_inter.mp hf).2 (mem_inter.mp hq).2 hne
  obtain ⟨b',hb⟩ : ∃ b', Side (star g v) f q e b' f q := by
    rw [hc.edges] at hev
    simp only [mem_insert,mem_singleton,hef,heq,or_false] at hev
    rcases hev with rfl|rfl
    · exact ⟨_,hc⟩
    exact ⟨c,by rw [hc.edges]; exact ⟨by rw [insert_comm],hc.ab.symm,hc.br,hc.bs,hc.ar,hc.as',
      .inr (.inl rfl)⟩⟩
  obtain ⟨hi1,hs1⟩ := order_side (hg.degree t) ha.edges
  obtain ⟨hi2,hs2⟩ := order_side (hg.degree v) hb.edges
  obtain ⟨A,hA,ha'⟩ := (hC t).read hi1 hs1
  obtain ⟨B,hB,hb'⟩ := (hC v).read hi2 hs2
  let F (x : E → Bool) := lam * (2 - 3 * diff (x e) (x f))
  let B' (i : Fin 4) := B i + lam * (2 - 3 * (if i = 0 ∨ i = 2 then 0 else 1 : ℝ))
  let C' (j) (x) := C j x + if j = v then F x else 0
  have hcost (y) : ∑ j, C' j y = (∑ j, C j y) + F y := by
    simp [C',sum_add_distrib]
  have hsum : B' 1 + B' 2 + B' 3 ≤ 0 := by
    simp [B']
    linarith only [hB.1]
  have hread (y) (hy : Even (∑ j ∈ star g v, (y j : Bool).toNat)) :
      C' v y = B' (cutState (y ∘ ![e,b',f,q])) := by
    have hpar := hy
    rw [← hs2,sum_image hi2.injOn] at hpar
    have hiff : y e = y f ↔ cutState (y ∘ ![e,b',f,q]) = 0 ∨
        cutState (y ∘ ![e,b',f,q]) = 2 := state_same (y ∘ ![e,b',f,q]) hpar 1
    simp only [C',F,B',if_true,hb' _ hy,diff,hiff]
  have hother (j) (_ : j ≠ t) (hj : j ≠ v) : StarPrice (star g j) (C' j) := by
    simpa [C',hj] using hC j
  obtain ⟨z,hz,hprice⟩ := split_sum_pair hA hsum (w f + w q)
  let D (j : Rest v) (x : E → Bool) := if j.val = t then z (cutState (x ∘ ![a,b,e,b']))
    else C' j.val x
  let W (j : E) := if j ∈ ({f,q} : Finset E) then 0 else w j
  have hW (j) : 0 ≤ W j := by unfold W; split <;> first | exact le_rfl | exact hw j
  have hD (j) : StarPrice (star (merge g h) j) (D j) := by
    by_cases hj : j.val = t
    · obtain ⟨hin,heim⟩ := order_side ((merge_quartic hg h hne hpair).degree _)
        (side_join h hne hpair ha hb).1
      exact ⟨_,hin,by rwa [show j = ⟨t,h⟩ from Subtype.ext hj],z,hz,fun _ => if_pos hj⟩
    rw [merge_other _ h j hj]
    simpa [D,hj] using hother j.val hj j.property
  have hd : D ⟨u,hv.symm⟩ = fun _ => 0 := by
    funext y; simp [D,ht.symm,C',hu,hv.symm]
  obtain ⟨i,x,H,hrows,hfee⟩ := test_of_reply hr (hi.trans (merge_other g h ⟨u,hv.symm⟩ ht.symm).symm)
    (hp W hW D hD hd) s
  obtain ⟨y,J,hy,hle⟩ := pair_test_lift (C := C') (A := A) (z := z) (lam := 0) (γ := 0)
    hg h ht hv hne hpair ha hb hother (by simpa [C',h] using ha') hread he
    (by simpa using fun p hp (_ : Bool) => hprice p hp) hi hrows
  refine ⟨i,y,J,hy,le_trans (sum_le_sum fun j _ => ?_) hfee⟩
  have hh : rowExcess w C' (y j) (J j) ≤ rowExcess W D (x j) (H j) := by
    simpa only [zero_mul,add_zero] using hle j
  change rowExcess w C (y j) (J j) + F (y j) ≤ _
  unfold rowExcess at hh ⊢
  rw [hcost] at hh
  linarith only [hh]

#print axioms adjacent_pair_test
end
end RailBridge.Paired
