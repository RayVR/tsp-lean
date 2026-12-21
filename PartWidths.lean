import PartPrices

/-!
# Cut sizes at a price level

Each odd part needs four edges in its cut. An even part needs eight.
If the total count is too small on an atom, an even part has a cut of size six.
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → Option V × Option V}
    {k : E → Fin 4} {P : Finset E} {r : V}

private theorem two_ends (p q : Option I) :
    (∑ i, jump (decide (p = some i)) (decide (q = some i))) ≤
      (if p = none then 0 else 1) + (if q = none then 0 else 1) := by
  calc
    _ ≤ ∑ i : I, ((if p = some i then 1 else 0) + (if q = some i then 1 else 0)) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hp : p = some i <;> by_cases hq : q = some i <;> simp [hp,hq,jump]
    _ = _ := by
      rw [sum_add_distrib]
      cases p <;> cases q <;> simp

private theorem cut_sum (hg : Quartic g) {l : V → I}
    (hl : Flat (interior g r) Pᶜ l) :
    (∑ i, boundary g (fun v => decide (Option.map l v = some i))) ≤ 2 * P.card + 4 := by
  have step (e : E) :
      (∑ i, jump (decide (Option.map l (g e).1 = some i))
                 (decide (Option.map l (g e).2 = some i))) ≤
      (if e ∈ P then 2 else 0) + (if e ∈ Paired.star g none then 1 else 0) := by
    have h := two_ends (Option.map l (g e).1) (Option.map l (g e).2)
    rcases hde : g e with ⟨_|u,_|v⟩
    · simp [jump]
    · simp [hde,Paired.star] at h ⊢
      omega
    · simp [hde,Paired.star] at h ⊢
      omega
    · by_cases he : e ∈ P
      · simpa [hde,Paired.star,he] using h
      · have heq : l u = l v := by simpa [Paired.interior,hde] using hl e (mem_compl.mpr he)
        simp [heq,jump]
  unfold boundary
  rw [sum_comm]
  refine (sum_le_sum (fun e _ => step e)).trans_eq ?_
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  simp [hg.degree,mul_comm]

variable [Fintype V]

omit [Fintype I] in
private theorem cut_size (hg : Quartic g) (hp : Proper g k) (hs : SixCuts g)
    {l : V → I} (hl : Function.Surjective l) (i : I)
    (hi : Even (univ.filter fun v => l v = i).card)
    (hne : boundary g (fun v => decide (Option.map l v = some i)) ≠ 6) :
    8 ≤ boundary g (fun v => decide (Option.map l v = some i)) := by
  let T := univ.filter fun v => Option.map l v = some i
  have hT : T = (univ.filter fun v => l v = i).image some := by
    ext x
    cases x <;> simp [T]
  have hcard : Even T.card := by
    rw [hT,card_image_of_injective _ (Option.some_injective V)]
    exact hi
  have hall := hp.even 0 (fun _ => 1) (by intro _ _; rfl)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hall
  have he := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hall
  have hcomp : Even Tᶜ.card := by
    rw [card_compl,even_iff_two_dvd]
    exact Nat.dvd_sub he (even_iff_two_dvd.mp hcard)
  have hn : 0 < T.card := by
    obtain ⟨v,hv⟩ := hl i
    exact card_pos.mpr ⟨some v,by simp [T,hv]⟩
  have hn' : 0 < Tᶜ.card := card_pos.mpr ⟨none,by simp [T]⟩
  obtain ⟨p,hp'⟩ := hcard
  obtain ⟨q,hq'⟩ := hcomp
  have low := hs T (by omega) (by omega)
  obtain ⟨j,hj⟩ := Paired.cut_even hg T
  have hmem : (fun v => decide (v ∈ T)) = (fun v => decide (Option.map l v = some i)) := by
    funext v
    simp [T]
  rw [hmem] at low hj
  omega

theorem even_six_of_excess (hg : Quartic g) (hp : Proper g k) (hs : SixCuts g)
    (r : V) (P : Finset E) (hbad : P.card + 2 < 2 * charge (interior g r) P) :
    let L := clusters (interior g r) Pᶜ univ
    ∃ i : ↥L.parts, Even i.val.card ∧
      boundary g (fun v => decide (v ∈ i.val.image some)) = 6 := by
  intro L
  let l := HalfCuts.label L
  have hf : Flat (interior g r) Pᶜ l := by
    intro e he
    have hmem : (interior g r e).2 ∈ L.part (interior g r e).1 := by
      rw [mem_part]
      exact ⟨mem_univ _,mem_univ _,fun b hb => hb e (mem_inter.mpr ⟨he,by simp⟩)⟩
    exact Subtype.ext (L.part_eq_of_mem (L.part_mem.mpr (mem_univ _)) hmem).symm
  by_contra! hn
  have lower (i : ↥L.parts) :
      4 + (if Even (univ.filter fun v => l v = i).card then 4 else 0) ≤
        boundary g (fun v => decide (Option.map l v = some i)) := by
    have hm (v : V) : l v = i ↔ v ∈ i.val := by
      constructor
      · intro h
        rw [← h]
        exact L.mem_part_self.mpr (mem_univ _)
      · exact fun h => Subtype.ext (L.part_eq_of_mem i.property h)
    split
    · next he =>
      apply cut_size hg hp hs (HalfCuts.label_surjective L) i he
      have hi : Even i.val.card := by
        rwa [show univ.filter (fun v => l v = i) = i.val by ext; simp [hm]] at he
      have heq : (fun v => decide (Option.map l v = some i)) =
          (fun v => decide (v ∈ i.val.image some)) := by
        funext v
        cases v <;> simp [hm]
      rw [heq]
      exact hn i hi
    · obtain ⟨v,hv⟩ := HalfCuts.label_surjective L i
      exact hg.cuts _ ⟨none,some v,by simp [l,hv]⟩
  have hc := (sum_le_sum (s := univ) (fun i _ => lower i)).trans (cut_sum hg hf)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_coe,
    smul_eq_mul,smul_eq_mul] at hc
  change P.card + 2 < 2 * (L.parts.card + evenCount l) at hbad
  unfold evenCount at hbad
  omega

#print axioms even_six_of_excess

/-- On an atom, failure at a price level implies an even part with a cut of size six. -/
theorem level_obstruction (hg : Quartic g) (hp : Proper g k) (hs : SixCuts g)
    (r : V) (w : E → ℝ)
    (h : ¬ ∀ t : ℝ, 0 ≤ t → let P := univ.filter fun e => t < w e
      2 * charge (interior g r) P ≤ P.card + 2) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ A ∈ (clusters (interior g r)
      (univ.filter fun e => w e ≤ t) univ).parts,
      Even A.card ∧ boundary g (fun v => decide (v ∈ A.image some)) = 6 := by
  push_neg at h
  obtain ⟨t,ht,hbad⟩ := h
  obtain ⟨i,he,hb⟩ := even_six_of_excess hg hp hs r
    (univ.filter fun e => t < w e) (lt_of_not_ge hbad)
  refine ⟨t,ht,i.val,?_,he,hb⟩
  rw [show (univ.filter fun e => w e ≤ t) = (univ.filter fun e => t < w e)ᶜ by
    ext; simp]
  exact i.property

#print axioms level_obstruction

/-- A common price on the edges away from the root satisfies the level test. -/
theorem common_price (hg : Quartic g) (hp : Proper g k) (hs : SixCuts g)
    (r : V) (w : E → ℝ) (a : ℝ)
    (hw : ∀ e, (interior g r e).1 ≠ (interior g r e).2 → w e = a) :
    ∀ t : ℝ, 0 ≤ t → let P := univ.filter fun e => t < w e
      2 * charge (interior g r) P ≤ P.card + 2 := by
  by_contra h
  obtain ⟨t,_,A,hA,he,_⟩ := level_obstruction hg hp hs r w h
  let L := clusters (interior g r) (univ.filter fun e => w e ≤ t) univ
  obtain ⟨u,hu⟩ := L.nonempty_of_mem_parts hA
  have hm : L.part u = A := L.part_eq_of_mem hA hu
  rw [← hm] at he
  by_cases ht : a ≤ t
  · have ha : L.part u = univ := by
      apply eq_univ_of_forall
      intro v
      rw [mem_part]
      refine ⟨mem_univ _,mem_univ _,fun f hf => interior_connected hg r f ?_ u v⟩
      intro e _
      by_cases hne : (interior g r e).1 = (interior g r e).2
      · exact congrArg f hne
      · exact hf e (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hw e hne).trans_le ht⟩,
          by simp⟩)
    have hn := hp.even 0 (fun _ => 1) (by intro _ _; rfl)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hn
    have h2 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hn
    rw [Fintype.card_option] at h2
    rw [ha,card_univ,even_iff_two_dvd] at he
    omega
  · have ha : L.part u = {u} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨L.mem_part_self.mpr (mem_univ _),?_⟩
      intro v hv
      have hx := (mem_part.mp hv).2.2 (fun x => decide (x = u)) (by
        intro e hem
        have heq : (interior g r e).1 = (interior g r e).2 := by
          by_contra hne
          exact ht ((hw e hne).symm.trans_le (mem_filter.mp (mem_inter.mp hem).1).2)
        exact congrArg (fun x => decide (x = u)) heq)
      simpa using hx
    simp [ha] at he

#print axioms common_price
end
end RailBridge.PairRank
