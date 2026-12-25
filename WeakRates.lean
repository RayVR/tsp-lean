import FlexibleRates

/-!
# Two fixed pairs at a contracted vertex

Omit port one. Parity makes the difference between ports zero and
two equal to the color of port three. Give port three a high frequency
in addition to the mate of each omission.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u t : V} {r : Fin 4 → E} {f : E} {C : V → (E → Bool) → ℝ}
    {D : Finset E} {M : V → Finset E}

omit [Fintype V] in
private theorem protect_two (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) (u : V) (hf : f ∈ D)
    (hd : D.card ≤ 2) (hu : D ⊆ insert f (star g u)) (c : E) :
    ∃ K : Finset E, K.card ≤ D.card + (if f ∈ star g u then 1 else 2) ∧ c ∈ K ∧
      ∀ d ∈ D, ∀ v, v ≠ u → ∀ B, B = M v ∨ B = star g v \ M v → d ∈ B →
        ∃ a ∈ K, B = {d,a} := by
  obtain ⟨A,ha,hc,hm₁⟩ := protect_mates hg hl hm u f c
  by_cases he : D.card = 1
  · have heq : D = {f} := by
      obtain ⟨e,h⟩ := card_eq_one.mp he
      rw [h,mem_singleton] at hf
      rwa [hf]
    refine ⟨insert c A,?_,mem_insert_self _ _,fun d hd v hv B hb h => ?_⟩
    · by_cases hh : f ∈ star g u
      · rw [if_pos hh,he,insert_eq_of_mem (hc hh)]
        exact ha
      rw [if_neg hh,he]
      have := card_insert_le c A
      omega
    rw [heq,mem_singleton] at hd
    subst d
    obtain ⟨a,h₁,h₂⟩ := hm₁ v hv B hb h
    exact ⟨a,mem_insert_of_mem h₁,h₂⟩
  have hpos := card_pos.mpr (show D.Nonempty from ⟨f,hf⟩)
  have h₂ : D.card = 2 := by omega
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (D.erase f).card = 1 by
    rw [card_erase_of_mem hf,h₂])
  have hD : D = {f,z} := by rw [← hz,insert_erase hf]
  have hzu : z ∈ star g u := by
    have hh : z ∈ D.erase f := hz ▸ mem_singleton_self _
    exact (mem_insert.mp (hu (mem_erase.mp hh).2)).resolve_left (mem_erase.mp hh).1
  obtain ⟨B,hb,hc',hm₂⟩ := protect_mates hg hl hm u z c
  refine ⟨A ∪ B,?_,mem_union_right _ (hc' hzu),fun d hd v hv X hX h => ?_⟩
  · have h := card_union_add_card_inter A B
    by_cases hh : f ∈ star g u
    · rw [if_pos hh]
      have := card_pos.mpr (show (A ∩ B).Nonempty from ⟨c,mem_inter.mpr ⟨hc hh,hc' hzu⟩⟩)
      omega
    rw [if_neg hh]; omega
  rw [hD,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl
  · obtain ⟨a,ha',heq⟩ := hm₁ v hv X hX h
    exact ⟨a,mem_union_left _ ha',heq⟩
  obtain ⟨a,hb',heq⟩ := hm₂ v hv X hX h
  exact ⟨a,mem_union_right _ hb',heq⟩

omit [Fintype V] in
private theorem protected_half (hg : Quartic g)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (h₁ : ¬ M u ⊆ D) (h₂ : ¬ star g u \ M u ⊆ D)
    (hdeg : ∀ v, v ≠ u → (D ∩ star g v).card ≤ 1)
    {K S : Finset E} (hsk : Disjoint S K) (hsu : Disjoint S (star g u))
    (hprotect : ∀ d ∈ D, ∀ v, v ≠ u → ∀ B, B = M v ∨ B = star g v \ M v → d ∈ B →
      ∃ a ∈ K, B = {d,a}) (v : V) (B : Finset E)
    (hb : B = M v ∨ B = star g v \ M v) (d : E) (hd : d ∈ B) (hd' : d ∈ D) :
    ∃ a ∈ B, a ∉ D ∧ a ∉ S := by
  have hB : B ⊆ star g v ∧ B.card = 2 := by
    rcases hb with rfl|rfl
    · exact hm v
    exact ⟨sdiff_subset,by rw [card_sdiff (hm v).1,hg.degree,(hm v).2]⟩
  by_cases hv : v = u
  · subst v
    have h : ¬ B ⊆ D := hb.elim (fun he => he.symm ▸ h₁) (fun he => he.symm ▸ h₂)
    obtain ⟨a,ha,ha'⟩ := not_subset.mp h
    exact ⟨a,ha,ha',disjoint_right.mp hsu (hB.1 ha)⟩
  obtain ⟨a,ha,he⟩ := hprotect d hd' v hv B hb hd
  have ha' : a ∈ B := by simp [he]
  refine ⟨a,ha',fun h => ?_,disjoint_right.mp hsk ha⟩
  have hda := card_le_one.mp (hdeg v hv) _ (mem_inter.mpr ⟨hd',hB.1 hd⟩)
    _ (mem_inter.mpr ⟨h,hB.1 ha'⟩)
  have := hB.2
  simp [he,hda] at this

omit [Fintype V] in
private theorem weak_difference (P : PairCharges g u C) {y : E → Bool} (hy : Parity g y)
    (h₁ : y (P.d t 1) = false) :
    diff (y (P.d t 0)) (y (P.d t 2)) = if y (P.d t 3) then 1 else 0 := by
  have he := hy t
  rw [← P.star_eq,sum_image (P.inj t).injOn,Fin.sum_univ_four,h₁] at he
  revert he
  cases y (P.d t 0) <;> cases y (P.d t 2) <;> cases y (P.d t 3) <;> norm_num [diff,Nat.even_iff]

omit [Fintype V] in
private theorem other_at_root (hf : f ∈ D) (s : Fin 4)
    (hcard : D.card = if (f ∈ star g u ↔ s = 0) then 1 else 2)
    (hr : (star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
      s ≠ 0 ∧ (star g u ∩ D).card = 2) : D ⊆ insert f (star g u) := by
  intro e he
  by_contra hn
  rw [mem_insert,not_or] at hn
  have hsub : ({e,f} : Finset E) ⊆ D := by simp [insert_subset_iff,he,hf]
  have hD := eq_of_subset_of_card_le hsub (by rw [card_pair hn.1,hcard]; split <;> decide)
  rw [← hD,card_pair hn.1] at hcard
  rw [← hD] at hr
  by_cases h : f ∈ star g u <;> by_cases hs : s = 0 <;>
    simp [hn.2,h,hs,inter_insert_of_not_mem] at hcard hr

/-- Two marks at t need at most four high frequencies away from
the root. The comparison edge f always has color false. -/
theorem PairCharges.weak_rates (P : PairCharges g u C)
    (hm : ∀ v, v ≠ t → ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0)
    (ht : t ≠ u) (ht' : P.a t 2 ≤ 0) (hf : P.d t 1 = f)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (s k : Fin 4) (hef : r k ≠ f) :
    ∃ K : Finset E, K.card ≤ (if s = 0 then (if f ∈ star g u then 2 else 4) else 3) ∧
      ∀ S : Finset E, Disjoint S K → Disjoint S (star g u) →
        (∀ v, (S.erase f ∩ star g v).card = 0 ∨ Odd (S.erase f ∩ star g v).card) →
        ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (y : J → E → Bool),
          p ∈ stdSimplex ℝ J ∧ (∀ i, Parity g (y i)) ∧
          RootMass s p (fun i => cutState (y i ∘ r)) ∧
          sep p y (r k) f = 2/3 ∧ (∀ v, (∑ i, p i * C v (y i)) ≤ 0) ∧
          ∀ a ∈ insert f (star g u)ᶜ, (∑ i, if y i a then p i else 0) =
            if a = f then 0 else if a ∈ S then 1/3 else 2/3 := by
  let R := r ∘ firstPort k
  have hr' : Function.Injective R := hr.comp (firstPort_injective _)
  have hi' : univ.image R = star g u := by
    unfold R
    rw [← image_image,firstPort_image,hi]
  have hr₀ : R 0 = r k := congrArg r (firstPort_zero k)
  have hrm (i) : R i ∈ star g u := hi' ▸ mem_image_of_mem R (mem_univ i)
  have hm' (v) : ∃ m : Fin 3, (v = t → m = 0) ∧ (v ≠ t → ∀ j, j ≠ m → P.a v j ≤ 0) := by
    by_cases hv : v = t
    · exact ⟨0,fun _ => rfl,fun h => (h hv).elim⟩
    obtain ⟨m,h⟩ := hm v hv
    exact ⟨m,fun h' => (hv h').elim,fun _ => h⟩
  choose m hm₀ hm₁ using hm'
  let j := if s = 0 then (1 : Fin 4) else s
  have hj : j ≠ 0 := by by_cases h : s = 0 <;> simp [j,h]
  let M (v : V) : Finset E :=
    if v = u then {R 0,R j} else {P.d v 0,P.d v (m v).succ}
  have hd (v i) : P.d v i ∈ star g v := P.star_eq v ▸ mem_image_of_mem _ (mem_univ i)
  have hM (v) : M v ⊆ star g v ∧ (M v).card = 2 := by
    by_cases hv : v = u
    · subst v
      simp [M,insert_subset_iff,hrm,card_pair (hr'.ne hj.symm)]
    have ne := (P.inj v).ne (Fin.succ_ne_zero (m v)).symm
    simp [M,hv,insert_subset_iff,hd,card_pair ne]
  obtain ⟨D,N,hsub,hfd,h₀,hcard,_,hdeg,h₁,h₂,hroot,_⟩ :=
    pinned_matching hg hl h6 hn (hrm 0) (hr₀.trans_ne hef) (hM u).1 (hM u).2 s
  have hD : D.card ≤ 2 := by rw [hcard]; split <;> decide
  have hu := other_at_root hfd s hcard hroot
  obtain ⟨K,hK,hK',hprotect⟩ := protect_two hg hl hM u hfd hD hu (P.d t 3)
  have hdegree (v) (hv : v ≠ u) : (D ∩ star g v).card ≤ 1 :=
    (card_le_card (inter_subset_inter_right hsub)).trans (hdeg v hv)
  refine ⟨K,hK.trans ?_,fun S hsk hsu hS => ?_⟩
  · rw [hcard]
    by_cases hx : f ∈ star g u <;> by_cases hs : s = 0 <;> simp [hx,hs]
  have heq : S \ D = S.erase f := by
    ext a
    rw [mem_sdiff,mem_erase]
    constructor
    · exact fun h => ⟨fun ha => h.2 (ha ▸ hfd),h.1⟩
    exact fun h => ⟨h.2,fun ha => disjoint_left.mp hsu h.2
      ((mem_insert.mp (hu ha)).resolve_left h.1)⟩
  obtain ⟨n,hn',X,hrows⟩ := selective_rates hg hl h6 hn hM hD (by rwa [heq])
    (protected_half hg hM h₁ h₂ hdegree hsk hsu hprotect)
  obtain ⟨p,y,_,hp,he,hR,hsep,hzero,hrate⟩ := P.law_on_sets hr' hi' s
    (m := m) (M := M) (fun hs => by simp [M,j,hs]) (fun v hv => by simp [M,hv])
    (hroot.imp_right fun h => ⟨h.1,h.2,h₀⟩) hsu hn' hrows
  refine ⟨_,inferInstance,p,y,hp,he,?_,?_,fun v => ?_,fun a ha => ?_⟩
  · have h (i) : cutState (y i ∘ R) = cutState (y i ∘ r) := by
      apply cutState_firstPort (y i ∘ r) _ k
      have h := he i u
      rwa [← hi,sum_image hr.injOn] at h
    simpa only [h] using hR
  · rw [← hr₀]
    refine Eq.trans ?_ ((hrate (R 0)).trans (by simp [h₀,disjoint_right.mp hsu (hrm 0)]))
    unfold sep rate
    exact sum_congr rfl fun i _ => by
      cases h : y i (R 0) <;> simp [h,diff,hzero f hfd]
  · apply pair_mean_nonpos P hp he
    intro a
    refine ⟨(hsep v a).1,fun ha => ?_⟩
    have hv : v ≠ u := by intro h; simp [h,P.root] at ha
    by_cases h : v = t
    · subst v
      fin_cases a
      · exact (hsep t 0).2 ht (hm₀ t rfl).symm
      · have h₃ : P.d t 3 ∉ D := by
          intro h'
          exact (P.inj t).ne (by decide : (3 : Fin 4) ≠ 1)
            (card_le_one.mp (hdegree t ht) _ (mem_inter.mpr ⟨h',hd t 3⟩)
              _ (mem_inter.mpr ⟨hf ▸ hfd,hd t 1⟩))
        refine Eq.trans ?_ ((hrate (P.d t 3)).trans (by simp [h₃,disjoint_right.mp hsk hK']))
        unfold sep rate
        refine sum_congr rfl fun i _ => ?_
        change p i * diff (y i (P.d t 0)) (y i (P.d t 2)) = _
        rw [weak_difference P (he i) (by rw [hf]; exact hzero f hfd i)]
        simp
      exact (not_lt.mpr ht' ha).elim
    exact (hsep v a).2 hv (by_contra fun h' => not_le_of_gt ha (hm₁ v h a h'))
  have iff' : a ∈ D ↔ a = f := by
    rcases mem_insert.mp ha with rfl|ha
    · simp [hfd]
    exact ⟨fun h => (mem_insert.mp (hu h)).resolve_right (mem_compl.mp ha),fun h => h ▸ hfd⟩
  simpa only [iff'] using hrate a

#print axioms PairCharges.weak_rates
end
end RailBridge.Paired
