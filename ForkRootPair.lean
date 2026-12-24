import ForkAgreement

/-!
# One comparison across a parallel pair at the root

Contract the pair and use each of the three root splits once.
Copy two of the four colors onto the parallel edges.
For test zero, the colors come from the nonroot end.
For every other test they come from the root end.
In both cases the comparison moves to one edge of the new root.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r p : Fin 4 → E} {w : E → ℝ}
    {C : V → (E → Bool) → ℝ}

omit [Fintype V] in
/-- Renumber the root edges. Preserve the sum of an arbitrary charge
over the three rows, including any comparison. -/
theorem testRows.rerank_rows {s i k : Fin 4} (hk : k ≠ 0)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    {x : Fin 3 → E → Bool} {H : Fin 3 → Finset E}
    (ht : testRows g u (r ∘ rerank k) (rerank k s) i x H)
    (F : (E → Bool) → Finset E → ℝ) :
    ∃ j y D, testRows g u r s j y D ∧
      (∑ l, F (y l) (D l)) = ∑ l, F (x l) (H l) := by
  let π : Equiv.Perm (Fin 3) := if s = 0 then Equiv.swap 0 ⟨k.val-1,by omega⟩ else 1
  have ha : allowedSplit s (rerank k i) := by
    rcases ht.1 with he|⟨hi,hn⟩
    · exact Or.inl ((rerank k).injective (he.trans (rerank_fix hk).symm))
    refine Or.inr ⟨fun h => hi ((rerank k).injective (h.trans (rerank_fix hk).symm)),?_⟩
    intro h
    exact hn (by rw [← h]; exact (Equiv.swap_apply_self 1 k i).symm)
  have hh (l) : testState (rerank k s) i (π l) = rerank k (testState s (rerank k i) l) := by
    by_cases h : s = 0
    · subst s
      have ht : ∀ k : Fin 4, k ≠ 0 → ∀ i : Fin 4, ∀ l : Fin 3,
          testState (rerank k 0) i (Equiv.swap 0 (⟨k.val-1,by omega⟩ : Fin 3) l) =
            rerank k (testState 0 (rerank k i) l) := by
        unfold testState rerank
        decide
      exact ht k hk i l
    have hn : rerank k s ≠ 0 := fun he => h ((rerank k).injective (he.trans (rerank_fix hk).symm))
    simp only [π,h,if_false,Equiv.Perm.one_apply,testState,hn]
    fin_cases l <;> simp [rerank_fix hk,rerank,Equiv.swap_apply_of_ne_of_ne
      (by decide : (0:Fin 4) ≠ 1) hk.symm]
  refine ⟨_,x ∘ π,H ∘ π,⟨ha,fun l => ht.2.1 _,fun l => ht.2.2.1 _,?_⟩,
    Equiv.sum_comp π (fun l => F (x l) (H l))⟩
  intro l
  have hpar := ht.2.1 (π l) u
  rw [← hi,sum_image hr.injOn] at hpar
  have hmap : ∀ k : Fin 4, k ≠ 0 → ∀ s, permState (rerank k) s = rerank k s := by
    unfold permState pattern cutState rerank
    decide
  apply (rerank k).injective
  rw [← hmap k hk,permState_eq _ ((x ∘ π) l ∘ r) hpar,← hh]
  exact ht.2.2.2 _

omit [Fintype V] in
private theorem pair_outside (h : u ≠ v)
    (he : r 0 ∈ star g u ∩ star g v) (hd : r 1 ∈ star g u ∩ star g v)
    {x y : E → Bool} (ho : ∀ d, d ≠ r 0 → d ≠ r 1 → y d = x d)
    (t : Rest v) (ht : t.val ≠ u) (j) (hj : j ∈ star g t.val) : y j = x j :=
  ho j (fun h' => outside_pair g h t ht he (h' ▸ hj))
    (fun h' => outside_pair g h t ht hd (h' ▸ hj))

omit [Fintype V] in
private theorem pair_away (h : u ≠ v)
    (he : r 0 ∈ star g u ∩ star g v) (hd : r 1 ∈ star g u ∩ star g v)
    {x y : E → Bool} (ho : ∀ d, d ≠ r 0 → d ≠ r 1 → y d = x d)
    {H D : Finset E} {b : Bool} (hc : Away (merge g h) ⟨u,h⟩ (color x b ∪ H))
    (hH : ∀ d ∈ H, d ∉ star g v → d ∈ D)
    (ha : ∃ j ∈ star g v, j ∉ star g u ∧ j ∈ color y b ∪ D) : Away g u (color y b ∪ D) := by
  intro z hz
  have neq (a : V) (ha : fold h a ≠ ⟨u,h⟩) : a ≠ u ∧ a ≠ v := by
    constructor
    · rintro rfl
      exact ha (by simp [fold,h])
    · rintro rfl
      exact ha (by simp [fold])
  have hrest : ∀ i j : Rest v, i.val ≠ u → j.val ≠ u → z i.val = z j.val := by
    intro i j hi hj
    refine hc (fun t => z t.val) ?_ i j (fun he => hi (congrArg Subtype.val he))
      (fun he => hj (congrArg Subtype.val he))
    intro d hD h₁ h₂
    obtain ⟨hu₁,hv₁⟩ := neq _ h₁
    obtain ⟨hu₂,hv₂⟩ := neq _ h₂
    simp only [merge,fold,dif_neg hv₁,dif_neg hv₂]
    by_cases hd' : (g d).1 = (g d).2
    · rw [hd']
    apply hz d _ hu₁ hu₂
    rcases mem_union.mp hD with hy|hy
    · apply mem_union_left
      have he' := pair_outside h he hd ho ⟨_,hv₁⟩ hu₁ d
        (by simp [star,Ne.symm hd'])
      simpa [color,he'] using hy
    exact mem_union_right _ (hH d hy (by simp [star,hv₁,hv₂]))
  obtain ⟨e,hv,hu,hy⟩ := ha
  have hex : ∃ i : Rest v, i.val ≠ u ∧ z v = z i.val := by
    have hl := nonloop_of_mem_star hv
    have h1 : (g e).1 ≠ u := fun ht => hu (by simp [star,← ht,Ne.symm hl])
    have h2 : (g e).2 ≠ u := fun ht => hu (by simp [star,← ht,hl])
    have hh := hz e hy h1 h2
    by_cases he' : (g e).1 = v
    · exact ⟨⟨_,by rw [← he']; exact hl.symm⟩,h2,he' ▸ hh⟩
    have hv' : (g e).2 = v := by simpa [star,he'] using hv
    exact ⟨⟨_,he'⟩,h1,hv' ▸ hh.symm⟩
  obtain ⟨i,hi,hzv⟩ := hex
  have hall (t) (ht : t ≠ u) : z t = z i.val := by
    by_cases hv : t = v
    · rwa [hv]
    exact hrest ⟨_,hv⟩ i ht hi
  exact fun j k hj hk => (hall j hj).trans (hall k hk).symm

private theorem copy_states :
    ∀ k : Fin 4, ∀ j : Fin 3, ∀ a b c d : Bool,
    Even (a.toNat + b.toNat + c.toNat + d.toNat) →
    cutState ![a,b,c,d] = (![1,2,3] : Fin 3 → Fin 4) j →
    let e := ![a,b,c,d] k
    let f := ![b,a,d,c] k
    Even (e.toNat + f.toNat + c.toNat + d.toNat) ∧
    Even (e.toNat + f.toNat + a.toNat + b.toNat) ∧
    (a = b ↔ j = 0) ∧
    cutState ![e,f,c,d] =
      (![![1,2,3],![1,3,2],![0,2,2],![0,3,3]] : Fin 4 → Fin 3 → Fin 4) k j ∧
    cutState ![e,f,a,b] =
      (![![0,2,2],![0,3,3],![1,2,3],![1,3,2]] : Fin 4 → Fin 3 → Fin 4) k j := by
  unfold cutState
  decide

private theorem copy_index (s : Fin 4) {z : Fin 4 → ℝ} (hz : PriceBound z) :
    ∃ (k i : Fin 4) (π : Equiv.Perm (Fin 3)), allowedSplit s i ∧
      (∀ j, (![![1,2,3],![1,3,2],![0,2,2],![0,3,3]] : Fin 4 → Fin 3 → Fin 4) k (π j) =
        testState s i j) ∧
      (∑ j, z ((![![0,2,2],![0,3,3],![1,2,3],![1,3,2]] : Fin 4 → Fin 3 → Fin 4) k j)) ≤ 0 := by
  by_cases hs : s = 0
  · subst s
    rcases hz.2 2 3 (by decide) (by decide) (by decide) with h|h
    · exact ⟨0,0,1,.inl rfl,by decide,by
        rw [Fin.sum_univ_three]; change z 0 + z 2 + z 2 ≤ 0; linarith⟩
    exact ⟨1,0,Equiv.swap 1 2,.inl rfl,by decide,by
      rw [Fin.sum_univ_three]; change z 0 + z 3 + z 3 ≤ 0; linarith⟩
  by_cases h : 2 = s
  · subst s
    refine ⟨3,3,1,.inr (by decide),by decide,?_⟩
    rw [Fin.sum_univ_three]
    change z 1 + z 3 + z 2 ≤ 0
    linarith only [hz.1]
  exact ⟨2,2,1,.inr ⟨by decide,h⟩,fun j => by simp only [testState,if_neg hs]; rfl,by
    rw [Fin.sum_univ_three]; exact hz.1⟩

omit [Fintype V] in
private theorem order_merged (hg : Quartic g) (h : u ≠ v)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hpair : star g u ∩ star g v = {r 0,r 1}) :
    ∃ a b : E, a ∈ star g v ∧ b ∈ star g v ∧ a ∉ star g u ∧ b ∉ star g u ∧ a ≠ b ∧
      Function.Injective ![r 0,r 1,a,b] ∧ univ.image ![r 0,r 1,a,b] = star g v ∧
      Function.Injective ![a,b,r 2,r 3] ∧
      univ.image ![a,b,r 2,r 3] = star (merge g h) ⟨u,h⟩ := by
  have h01 := hr.ne (by decide : (0 : Fin 4) ≠ 1)
  have he : r 0 ∈ star g u ∩ star g v := by simp [hpair]
  have hd : r 1 ∈ star g u ∩ star g v := by simp [hpair]
  have hu : Side (star g u) (r 0) (r 1) (r 2) (r 3) (r 0) (r 1) := by
    refine ⟨?_,hr.ne (by decide),hr.ne (by decide),hr.ne (by decide),hr.ne (by decide),
      hr.ne (by decide),.inr (.inl rfl)⟩
    rw [← hi,show (univ : Finset (Fin 4)) = {2,3,0,1} by decide]
    simp only [image_insert,image_singleton]
  obtain ⟨a,b,hv⟩ := choose_side (hg.degree v) h01 (mem_inter.mp he).2 (mem_inter.mp hd).2
    (mem_inter.mp he).2 (mem_inter.mp hd).2 h01
  have ha : a ∈ star g v := by simp [hv.edges]
  have hb : b ∈ star g v := by simp [hv.edges]
  have hma : a ∉ star g u := fun h' => by
    have he := mem_inter.mpr ⟨h',ha⟩
    simp [hpair,hv.ar,hv.as'] at he
  have hmb : b ∉ star g u := fun h' => by
    have he := mem_inter.mpr ⟨h',hb⟩
    simp [hpair,hv.br,hv.bs] at he
  have hv' : star g v = {r 0,r 1,a,b} := by rw [hv.edges]; ext; simp; tauto
  obtain ⟨hp,hp'⟩ := order_side (hg.degree v) hv'
  have hm : star (merge g h) ⟨u,h⟩ = {a,b,r 2,r 3} := by
    rw [(side_join h h01 hpair hu hv).1]; ext; simp; tauto
  exact ⟨a,b,ha,hb,hma,hmb,hv.ab,hp,hp',order_side ((merge_quartic hg h h01 hpair).degree _) hm⟩

/-- Each test on the original graph needs only test zero on the contraction.
The second edge stays in place. The first edge moves to a selected root edge.
A price difference on the two edges that attach v gives an additional saving. -/
private theorem ordered_root_test (hg : Quartic g)
    (h : u ≠ v) (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hpair : star g u ∩ star g v = {r 0,r 1})
    {f : E} (hf : f ∉ star g u)
    (hw : ∀ d, 0 ≤ w d) (hu : ∀ d ∈ star g u, w d = 0)
    (hC : ∀ t, StarPrice (star g t) (C t)) (hzero : C u = fun _ => 0)
    (s : Fin 4) (Φ : Bool → Bool → ℝ) :
    let G := merge g h
    let o : Rest v := ⟨u,h⟩
    ∃ (W : E → ℝ) (A : Rest v → (E → Bool) → ℝ) (t : Fin 4 → E) (k : Fin 4),
      (∀ d, 0 ≤ W d) ∧ (∀ d ∈ star G o, W d = 0) ∧
      (∀ j, StarPrice (star G j) (A j)) ∧ A o = (fun _ => 0) ∧
      Function.Injective t ∧ univ.image t = star G o ∧
      ∀ i x H, testRows G o t 0 i x H →
        ∃ l y D, testRows g u r s l y D ∧
          (∑ j, (rowExcess w C (y j) (D j) + Φ (y j (r 0)) (y j f))) +
            3 * |w (t 0) - w (t 1)| ≤
              ∑ j, (rowExcess W A (x j) (H j) + Φ (x j (t k)) (x j f)) := by
  intro G o
  obtain ⟨a,b,ha,hb,hma,hmb,hab,hp,hp',ht,ht'⟩ := order_merged hg h hr hi hpair
  obtain ⟨z,hz,hread⟩ := (hC v).read hp hp'
  obtain ⟨k,l,π,hal,hstate,hpay⟩ := copy_index s hz
  let t := ![a,b,r 2,r 3]
  let K : Finset E := {a,b}
  let W (d) := if d ∈ K then 0 else w d
  let A (i : Rest v) := C i.val
  have hW (d) : 0 ≤ W d := by unfold W; split <;> first | exact le_rfl | exact hw d
  have hWr (d) (hd : d ∈ star G o) : W d = 0 := by
    rw [← ht'] at hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    have hm (i) : w (r i) = 0 := hu _ (hi ▸ mem_image_of_mem r (mem_univ i))
    fin_cases j <;> simp [W,K,hm]
  have hA (i : Rest v) : StarPrice (star G i) (A i) := by
    by_cases hi : i.val = u
    · have he : A i = fun _ => 0 := by simp [A,hi,hzero]
      rw [he]
      exact StarPrice.zero ((merge_quartic hg h (hr.ne (by decide)) hpair).degree _)
    rw [show star G i = star g i.val from merge_other g h i hi]
    exact hC _
  refine ⟨W,A,t,k,hW,hWr,hA,hzero,ht,ht',?_⟩
  intro i x H hrows
  let p := ![r 0,r 1,a,b]
  let q := ![b,a,r 3,r 2]
  let y (j : Fin 3) (d : E) := if d = r 0 then x j (t k) else
    if d = r 1 then x j (q k) else x j d
  have ho (j d) (he : d ≠ r 0) (hd : d ≠ r 1) : y j d = x j d := by simp [y,he,hd]
  have hx (j d) (hd : d ∉ star g u) : y j d = x j d :=
    ho j d (fun he => hd (he ▸ hi ▸ mem_image_of_mem r (mem_univ 0)))
      (fun he => hd (he ▸ hi ▸ mem_image_of_mem r (mem_univ 1)))
  have he : r 0 ∈ star g u ∩ star g v := by simp [hpair]
  have hd : r 1 ∈ star g u ∩ star g v := by simp [hpair]
  have hkeep (j) (w : Rest v) (hn : w.val ≠ u) := pair_outside h he hd (ho j) w hn
  let U : Fin 4 → Fin 3 → Fin 4 := ![![1,2,3],![1,3,2],![0,2,2],![0,3,3]]
  let V' : Fin 4 → Fin 3 → Fin 4 := ![![0,2,2],![0,3,3],![1,2,3],![1,3,2]]
  have htable (j) : Parity g (y j) ∧ (x j a = x j b ↔ j = 0) ∧
      cutState (y j ∘ r) = U k j ∧ C v (y j) = z (V' k j) := by
    have htpar := hrows.2.1 j o
    rw [← ht',sum_image ht.injOn,Fin.sum_univ_four] at htpar
    have hxs : x j ∘ t = ![x j a,x j b,x j (r 2),x j (r 3)] := by funext d; fin_cases d <;> rfl
    have hxt := hrows.2.2.2 j
    rw [hxs] at hxt
    obtain ⟨h1,h2,h3,h4,h5⟩ := copy_states k j (x j a) (x j b) (x j (r 2)) (x j (r 3)) htpar hxt
    have htq : x j ∘ q = ![x j b,x j a,x j (r 3),x j (r 2)] := by funext d; fin_cases d <;> rfl
    rw [← hxs,← htq] at h1 h2 h4 h5
    have h0 : y j (r 0) = x j (t k) := if_pos rfl
    have h1' : y j (r 1) = x j (q k) := by simp [y,hr.ne (by decide : (1 : Fin 4) ≠ 0)]
    have h2' := ho j (r 2) (hr.ne (by decide)) (hr.ne (by decide))
    have h3' := ho j (r 3) (hr.ne (by decide)) (hr.ne (by decide))
    have hv : Even (∑ d ∈ star g v, (y j d).toNat) := by
      rw [← hp',sum_image hp.injOn,Fin.sum_univ_four]
      change Even ((y j (r 0)).toNat + (y j (r 1)).toNat + (y j a).toNat + (y j b).toNat)
      rw [h0,h1',hx j a hma,hx j b hmb]
      exact h2
    refine ⟨?_,h3,?_,?_⟩
    · intro i
      by_cases hvi : i = v
      · exact hvi.symm ▸ hv
      by_cases hui : i = u
      · rw [hui,← hi,sum_image hr.injOn,Fin.sum_univ_four,h0,h1',h2',h3']
        exact h1
      have hh := hrows.2.1 j ⟨i,hvi⟩
      rw [merge_other g h _ hui] at hh
      rwa [sum_congr rfl (fun d hd => congrArg Bool.toNat (hkeep j ⟨i,hvi⟩ hui d hd))]
    · have hye : y j ∘ r = ![x j (t k),x j (q k),x j (r 2),x j (r 3)] := by
        funext d; fin_cases d
        exact h0
        exact h1'
        exact h2'
        exact h3'
      rw [hye]
      exact h4
    · have hye : y j ∘ p = ![x j (t k),x j (q k),x j a,x j b] := by
        funext d; fin_cases d
        exact h0
        exact h1'
        exact hx j a hma
        exact hx j b hmb
      rw [hread _ hv,hye]
      exact congrArg z h5
  obtain ⟨c,hc,hcv,hcu,hcw⟩ : ∃ c ∈ K, c ∈ star g v ∧ c ∉ star g u ∧
      w c = min (w a) (w b) := by
    rcases le_total (w a) (w b) with h|h
    · exact ⟨a,by simp [K],ha,hma,(min_eq_left h).symm⟩
    exact ⟨b,by simp [K],hb,hmb,(min_eq_right h).symm⟩
  let D (j) := if j = (0 : Fin 3) then insert c (H j \ K) else H j \ K
  have hcon (j) (B : Bool) : Away g u (color (y j) B ∪ D j) := by
    refine pair_away h he hd (ho j) (hrows.2.2.1 j B) ?_ ?_
    · intro d hd hn
      have hm : d ∈ H j \ K := mem_sdiff.mpr ⟨hd,fun ha' => hn (by
        simp only [K,mem_insert,mem_singleton] at ha'
        rcases ha' with rfl|rfl <;> assumption)⟩
      unfold D
      split
      · exact mem_insert_of_mem hm
      exact hm
    by_cases hj : j = 0
    · exact ⟨c,hcv,hcu,mem_union_right _ (by simp [D,hj])⟩
    have hd : x j a ≠ x j b := mt (htable j).2.1.mp hj
    have hh : x j a = B ∨ x j b = B :=
      (by decide : ∀ a b c : Bool, a ≠ b → a = c ∨ b = c) _ _ B hd
    rcases hh with h|h
    · exact ⟨a,ha,hma,mem_union_left _ (by simp [color,hx j a hma,h])⟩
    exact ⟨b,hb,hmb,mem_union_left _ (by simp [color,hx j b hmb,h])⟩
  refine ⟨l,y ∘ π,D ∘ π,⟨hal,fun j => (htable _).1,fun j => hcon _,
    fun j => (htable _).2.2.1.trans (hstate j)⟩,?_⟩
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp π (fun j => rowExcess w C (y j) (D j) + Φ (y j (r 0)) (y j f))]
  have htotal : (∑ d, W d) + (w a + w b) = ∑ d, w d := by
    unfold W
    rw [edge_costs,← sum_pair hab, sum_sdiff (subset_univ K)]
  have hvtx (j) : ∑ d, C d (y j) = (∑ d, A d (x j)) + z (V' k j) := by
    rw [rest_sum v,(htable j).2.2.2]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases hne : i.val = u
    · simp [A,hne,hzero]
    exact (hC i.val).congr (hkeep j i hne)
  have hrepair (j) : (∑ d ∈ D j, w d) =
      (∑ d ∈ H j, W d) + if j = 0 then min (w a) (w b) else 0 := by
    unfold D W
    rw [edge_costs]
    split
    · rw [sum_insert (fun h => (mem_sdiff.mp h).2 hc),hcw,add_comm]
    exact (add_zero _).symm
  have hfee (j) : rowExcess w C (y j) (D j) + Φ (y j (r 0)) (y j f) =
      (rowExcess W A (x j) (H j) + Φ (x j (t k)) (x j f)) + z (V' k j) +
        (6 * (if j = 0 then min (w a) (w b) else 0) - (w a + w b)) := by
    unfold rowExcess
    rw [hx j f hf,show y j (r 0) = x j (t k) from if_pos rfl,hvtx,hrepair,← htotal]
    ring
  simp only [hfee,sum_add_distrib]
  have hsum : (∑ j : Fin 3, (6 * (if j = 0 then min (w a) (w b) else 0) - (w a + w b))) +
      3 * |w (t 0) - w (t 1)| = 0 := by
    change _ + 3 * |w a - w b| = 0
    rw [Fin.sum_univ_three]
    simp
    rcases le_total (w a) (w b) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  change (∑ j, z (V' k j)) ≤ 0 at hpay
  linarith only [hsum,hpay]

/-- A comparison can use either parallel edge in any numbering of the root.
The contraction also works in the presence of loops from earlier contractions. -/
theorem parallel_root_test (hg : Quartic g)
    (h : u ≠ v) (hr : Function.Injective r) (hi : univ.image r = star g u)
    (a : Fin 4) {d : E} (hne : r a ≠ d) (hpair : star g u ∩ star g v = {r a,d})
    {f : E} (hf : f ∉ star g u)
    (hw : ∀ d, 0 ≤ w d) (hu : ∀ d ∈ star g u, w d = 0)
    (hC : ∀ t, StarPrice (star g t) (C t)) (hzero : C u = fun _ => 0)
    (s : Fin 4) (Φ : Bool → Bool → ℝ) :
    let G := merge g h
    let o : Rest v := ⟨u,h⟩
    ∃ (W : E → ℝ) (A : Rest v → (E → Bool) → ℝ) (t : Fin 4 → E) (k : Fin 4),
      (∀ d, 0 ≤ W d) ∧ (∀ d ∈ star G o, W d = 0) ∧
      (∀ j, StarPrice (star G j) (A j)) ∧ A o = (fun _ => 0) ∧
      Function.Injective t ∧ univ.image t = star G o ∧
      ∀ i x H, testRows G o t 0 i x H →
        ∃ l y D, testRows g u r s l y D ∧
          (∑ j, (rowExcess w C (y j) (D j) + Φ (y j (r a)) (y j f))) +
            3 * |w (t 0) - w (t 1)| ≤
              ∑ j, (rowExcess W A (x j) (H j) + Φ (x j (t k)) (x j f)) := by
  let p := r ∘ firstPort a
  have he : p 0 = r a := congrArg r (firstPort_zero a)
  have hp : Function.Injective p := hr.comp (firstPort_injective _)
  have hpi : univ.image p = star g u := by
    unfold p
    rw [← image_image,firstPort_image,hi]
  have hd : d ∈ star g u := (mem_inter.mp
    (show d ∈ star g u ∩ star g v by simp [hpair])).1
  obtain ⟨j,_,hj⟩ := mem_image.mp (hpi.symm ▸ hd)
  have hj0 : j ≠ 0 := fun h => hne (he.symm.trans (h ▸ hj))
  have h0 : (p ∘ rerank j) 0 = r a := by simp only [Function.comp_apply,rerank_fix hj0,he]
  have h1 : (p ∘ rerank j) 1 = d := by
    simp only [rerank,Function.comp_apply,Equiv.swap_apply_left]
    exact hj
  obtain ⟨W,A,t,k,hW,hU,hA,hZ,ht,hI,hL⟩ :=
    ordered_root_test hg h (hp.comp (rerank j).injective)
      (by rw [← image_image,image_univ_of_surjective (rerank j).surjective,hpi])
      (by rw [h0,h1,hpair]) hf hw hu hC hzero (rerank j s) Φ
  refine ⟨W,A,t,k,hW,hU,hA,hZ,ht,hI,fun i x H hx => ?_⟩
  obtain ⟨l,y,D,hy,hle⟩ := hL i x H hx
  obtain ⟨z,Y,F,hY,hcost⟩ := hy.rerank_rows hj0 hp hpi
    (fun y D => rowExcess w C y D + Φ (y (r a)) (y f))
  refine ⟨z,Y,F,⟨hY.1,hY.2.1,hY.2.2.1,fun i => ?_⟩,?_⟩
  · have hpar := hY.2.1 i u
    rw [← hi,sum_image hr.injOn] at hpar
    exact (cutState_firstPort (Y i ∘ r) hpar a).symm.trans (hY.2.2.2 i)
  rw [hcost]
  rwa [h0] at hle

#print axioms parallel_root_test

omit [DecidableEq E] in
/-- If each proper four-edge cut isolates one of the two prescribed
pairs, only the other pair can give such a cut after contraction. -/
theorem merge_four (h : u ≠ v) {a b : V}
    (hc : ∀ T : Finset V, 2 ≤ T.card → 2 ≤ Tᶜ.card →
      boundary g (fun x => decide (x ∈ T)) = 4 →
      (T.card = 2 ∨ Tᶜ.card = 2) ∧ (u ∈ T ↔ v ∈ T) ∧
        (a ∈ T ↔ b ∈ T) ∧ (u ∈ T ↔ a ∉ T))
    (S : Finset (Rest v)) (ho : (⟨u,h⟩ : Rest v) ∉ S)
    (hs : 2 ≤ S.card) (ht : 2 ≤ Sᶜ.card)
    (h4 : boundary (merge g h) (fun x => decide (x ∈ S)) = 4) :
    S.card = 2 ∧ fold h a ∈ S ∧ fold h b ∈ S := by
  let T := S.image Subtype.val
  have hval (x) : x ∈ T ↔ fold h x ∈ S := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      simpa [fold,i.property] using hi
    intro hx
    by_cases hv : x = v
    · simp [fold,hv,ho] at hx
    exact mem_image.mpr ⟨⟨x,hv⟩,by simpa [fold,hv] using hx,rfl⟩
  have hT : T.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hTc : Tᶜ.card = Sᶜ.card + 1 := by
    rw [card_compl,card_compl,hT]
    have hsize : Fintype.card (Rest v) = Fintype.card V - 1 := by simp [Rest]
    have := card_le_univ S
    omega
  have hT4 : boundary g (fun x => decide (x ∈ T)) = 4 := by
    simpa only [boundary,merge,hval] using h4
  obtain ⟨hl,_,hab,hua⟩ := hc T (by omega) (by omega) hT4
  have hu : u ∉ T := by simp [hval,fold,h,ho]
  have ha : a ∈ T := by_contra fun hh => hu (hua.mpr hh)
  exact ⟨by omega,(hval a).mp ha,(hval b).mp (hab.mp ha)⟩

#print axioms merge_four
end
end RailBridge.Paired
