import OddRates
import ForkGraph
import Prescribed.Separators

/-!
# An odd set of incident edges after root omissions

Delete the root. If the number of remaining vertices is odd, delete
one neighbor on an omitted edge. Each other omitted edge forbids one
interior edge. The remaining graph has a subgraph with all degrees odd.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {U : Finset V} {A D : Finset E}

theorem odd_subset (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : U ≠ univ) (hs : 3 ≤ U.card) (he : Even U.card)
    (hc : (border g U).card + 2*A.card ≤ 8 ∨
      ((border g U).card + 2*A.card ≤ 10 ∧ ∀ v ∈ U, ¬ star g v ⊆ border g U ∪ A)) :
    ∃ L ⊆ inside g U \ A, ∀ v ∈ U, Odd (L ∩ star g v).card := by
  have hc' (f : V → ZMod 2) (hf : ∀ e ∈ inside g U \ A, Binary.diff g f e = 0)
      (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U) : f y = f x := by
    by_contra hne
    let S := U.filter fun v => f v = f x
    let T := U \ S
    have h1 : x ∈ S := by simp [S,hx]
    have h2 : y ∈ T := by simp [T,S,hy,hne]
    obtain ⟨r,_,hr⟩ := exists_mem_not_mem_of_card_lt_card
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hn⟩))
    have hlow (B : Finset V) (hb : B ⊆ U) (z : V) (hz : z ∈ B)
        (w : V) (hw : w ∈ U) (ho : w ∉ B) :
        4 ≤ (border g B).card ∧ (2 ≤ B.card → 6 ≤ (border g B).card) := by
      rw [card_border_boundary]
      refine ⟨hg.cuts _ ⟨z,w,by simp [hz,ho]⟩,fun h => h6 B h ?_⟩
      have hrw : r ≠ w := by rintro rfl; exact hr hw
      rw [← card_pair hrw]
      exact card_le_card (by simp [insert_subset_iff,ho,show r ∉ B from fun h => hr (hb h)])
    have hS := hlow S (filter_subset _ _) x h1 y hy (mem_sdiff.mp h2).2
    have hT := hlow T sdiff_subset y h2 x hx (by simp [T,h1])
    have hmem (e : E) (hea : e ∉ A) :
        (e ∈ border g S ∨ e ∈ border g T → e ∈ border g U) ∧
        ¬ (e ∈ border g S ∧ e ∈ border g T) := by
      have heq (h : (g e).1 ∈ U) (k : (g e).2 ∈ U) : f (g e).1 = f (g e).2 :=
        sub_eq_zero.mp (hf e (mem_sdiff.mpr ⟨mem_inside.mpr ⟨h,k⟩,hea⟩))
      by_cases h : (g e).1 ∈ U <;> by_cases k : (g e).2 ∈ U <;>
        simp [T,S,h,k] at heq ⊢
      simp [heq]
    have hsub : border g S ∪ border g T ⊆ border g U ∪ A := by
      intro e he
      exact mem_union.mpr (or_iff_not_imp_right.mpr fun h => (hmem e h).1 (mem_union.mp he))
    have hint : border g S ∩ border g T ⊆ A :=
      fun e he => by_contra fun h => (hmem e h).2 (mem_inter.mp he)
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    have hi := card_le_card hint
    have hst := card_union_add_card_inter (border g S) (border g T)
    have ht : T.card = U.card - S.card := card_sdiff (filter_subset _ _)
    rcases hc with h|⟨h,hfree⟩
    · omega
    have hns (v) (hv : v ∈ U) (B : Finset V) (hb : v ∈ B)
        (hsub' : border g B ⊆ border g U ∪ A) : 2 ≤ B.card := by
      by_contra! hs
      have heq : B = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
        (by rw [card_singleton]; omega)).symm
      have hstar : border g B = star g v := by ext e; simp [heq,star]
      exact hfree v hv (hstar ▸ hsub')
    have hs' := hns x hx S h1 (Subset.trans subset_union_left hsub)
    have ht' := hns y hy T h2 (Subset.trans subset_union_right hsub)
    omega
  let z : V → ZMod 2 := fun v => if v ∈ U then 1 else 0
  obtain ⟨L,hL,hm⟩ := exists_marked_subset (g := g) (C := inside g U \ A) z (by
    intro f hf
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    simp only [z,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [sum_congr rfl fun y hy => hc' f hf x hx y hy,sum_const,nsmul_eq_mul]
    exact mul_eq_zero_of_left
      ((ZMod.natCast_zmod_eq_zero_iff_dvd U.card 2).mpr (even_iff_two_dvd.mp he)) _)
  refine ⟨L,hL,fun v hv => ?_⟩
  rw [← Nat.not_even_iff_odd,← ZMod.eq_zero_iff_even,hm.parity hl]
  simp [z,hv]

variable {M : V → Finset E}

omit [Fintype V] in
private theorem forbidden_mates (hl : ∀ e, (g e).1 ≠ (g e).2) (hg : Quartic g)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) (hd : D ⊆ star g u) :
    ∃ b : E → E, ∀ d ∈ D, ∀ v, v ≠ u → ∀ B : Finset E,
      B = M v ∨ B = star g v \ M v → d ∈ B → B = {d,b d} := by
  apply Classical.axiomOfChoice (r := fun d b => d ∈ D → ∀ v, v ≠ u → ∀ B : Finset E,
      B = M v ∨ B = star g v \ M v → d ∈ B → B = {d,b})
  intro d
  by_cases h : d ∈ D
  · let t := if (g d).1 = u then (g d).2 else (g d).1
    have ht : d ∈ star g t := by unfold t; rw [star_iff hl]; split <;> simp
    let S := if d ∈ M t then M t else star g t \ M t
    have hs : S.card = 2 := by
      unfold S
      split
      · exact (hm t).2
      rw [card_sdiff (hm t).1,hg.degree,(hm t).2]
    have hd' : d ∈ S := by by_cases ha : d ∈ M t <;> simp [S,ha,ht]
    obtain ⟨b,hb⟩ := card_eq_one.mp
      (show (S.erase d).card = 1 by rw [card_erase_of_mem hd',hs])
    refine ⟨b,fun _ v hv B hB hdB => ?_⟩
    have hvd : d ∈ star g v := by
      rcases hB with rfl|rfl
      · exact (hm v).1 hdB
      exact (mem_sdiff.mp hdB).1
    have he : t = v := by
      have hh := (star_iff hl).mp (hd h)
      have hk := (star_iff hl).mp hvd
      unfold t
      split
      · next h => exact hk.resolve_left (fun he => hv (he.symm.trans h))
      · next h => exact hk.resolve_right (fun he => hv (he.symm.trans (hh.resolve_left h)))
    subst v
    have hbs : B = S := by
      rcases hB with rfl|rfl
      · exact (if_pos hdB).symm
      exact (if_neg (mem_sdiff.mp hdB).2).symm
    rw [hbs,← hb,insert_erase hd']
  exact ⟨d,fun hd' => (h hd').elim⟩

private theorem odd_away (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hd : D ⊆ star g u) (hD : D.Nonempty) (R : Finset E) (hcard : D.card + R.card ≤ 2)
    (b : E → E) (hmate : ∀ d ∈ D, ∀ v, v ≠ u → d ∈ star g v → b d ∈ star g v) :
    ∃ L : Finset E, Disjoint L (star g u) ∧ Disjoint L (D.image b ∪ R) ∧
      ∀ v, v ≠ u → Odd (L ∩ star g v).card ∨
        (L ∩ star g v = ∅ ∧ (D ∩ star g v).Nonempty) := by
  obtain ⟨p,hp,he⟩ := number_star _ (hg.degree u)
  obtain ⟨a,ha⟩ := arms_of_simple (h6.simple hg hn) hp he
  have hn' : 5 ≤ Fintype.card V := by
    have h := Fintype.card_le_of_injective a ha.simple
    simp [Rest] at h
    omega
  obtain ⟨d,hd'⟩ := hD
  obtain ⟨i,_,hi⟩ := mem_image.mp (show d ∈ univ.image p from he ▸ hd hd')
  let t := (a i).val
  have ht : t ≠ u := (a i).property
  have htd : d ∈ star g t := hi ▸ (ha.incident i (a i)).mpr rfl
  have hu (L U : Finset E) (S : Finset V) (hL : L ⊆ inside g S \ U)
      (x : V) (hx : x ∉ S) : Disjoint L (star g x) := by
    refine disjoint_left.mpr fun e he hk => ?_
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_sdiff.mp (hL he)).1
    rcases (star_iff hl).mp hk with h|h
    · exact hx (h ▸ h₁)
    exact hx (h ▸ h₂)
  by_cases hh : Even (Fintype.card V - 1)
  · let S := univ.erase u
    have hs : S.card = Fintype.card V - 1 := by simp [S]
    have hx : u ∉ S := by simp [S]
    have hb : border g S = star g u := by
      ext e
      simp [S,star]
      tauto
    obtain ⟨L,hL,ho⟩ := odd_subset (U := S) (A := D.image b ∪ R) hg hl h6
      (fun h => hx (h ▸ mem_univ _)) (by omega) (hs.symm ▸ hh)
        (.inl (by
          rw [hb,hg.degree]
          have := card_image_le (f := b) (s := D)
          have := card_union_le (D.image b) R
          omega))
    exact ⟨L,hu _ _ _ hL u hx,disjoint_left.mpr fun _ h => (mem_sdiff.mp (hL h)).2,
      fun v hv => .inl (ho v (by simp [S,hv]))⟩
  let S : Finset V := ({u,t} : Finset V)ᶜ
  have hs : S.card = Fintype.card V - 2 := by unfold S; rw [card_compl,card_pair ht.symm]
  have hx : u ∉ S := by simp [S]
  have hy : t ∉ S := by simp [S]
  have hb : (border g S).card ≤ 6 := by
    have h : border g S = border g {u,t} := by ext e; simp [S]; tauto
    rw [h,card_border_boundary]
    simp only [mem_insert,mem_singleton]
    have h₁ := card_pos.mpr (show (star g u ∩ star g t).Nonempty from
      ⟨d,mem_inter.mpr ⟨hd hd',htd⟩⟩)
    have h₂ := pair_boundary hg ht.symm
    omega
  obtain ⟨L,hL,ho⟩ := odd_subset (U := S) (A := (D.erase d).image b ∪ R) hg hl h6
    (fun h => hx (h ▸ mem_univ _)) (by omega)
    (by rw [Nat.even_iff] at hh ⊢; omega) (.inl (by
      have hh' := card_image_le (f := b) (s := D.erase d)
      rw [card_erase_of_mem hd'] at hh'
      have := card_union_le ((D.erase d).image b) R
      have := card_pos.mpr (show D.Nonempty from ⟨d,hd'⟩)
      omega))
  have hl' := hu _ _ _ hL t hy
  refine ⟨L,hu _ _ _ hL u hx,?_,fun v hv => ?_⟩
  · refine disjoint_left.mpr fun e he he' => ?_
    have hh' := (mem_union.mp he').resolve_right (fun h =>
      (mem_sdiff.mp (hL he)).2 (mem_union_right _ h))
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hh'
    by_cases h : c = d
    · subst c
      exact disjoint_left.mp hl' he (hmate d hd' t ht htd)
    exact (mem_sdiff.mp (hL he)).2 (mem_union_left _
      (mem_image_of_mem b (mem_erase.mpr ⟨h,hc⟩)))
  by_cases h : v = t
  · subst v
    exact .inr ⟨disjoint_iff_inter_eq_empty.mp hl',d,mem_inter.mpr ⟨hd',htd⟩⟩
  exact .inl (ho v (by simp [S,hv,h]))


omit [Fintype V] in
/-- An omitted edge needs an active mate. Each other pair can use either
positive frequency. -/
theorem rates_of_odd (hg : Quartic g) (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    {L R : Finset E} {J : Finset V} (hd : ∀ v, v ≠ u → (D ∩ star g v).card ≤ 1)
    (hr : ¬ M u ⊆ D) (hr' : ¬ star g u \ M u ⊆ D)
    (hL : Disjoint L (star g u)) (hR : Disjoint L R) (hD : Disjoint L D)
    (hmate : ∀ v, v ≠ u → ∀ B : Finset E, B = M v ∨ B = star g v \ M v →
      ∀ d ∈ D, d ∈ B → ∀ e ∈ B, e ≠ d → e ∉ L)
    (ho : ∀ v, v ≠ u → Odd (L ∩ star g v).card ∨
      (L ∩ star g v = ∅ ∧ (v ∉ J → (D ∩ star g v).Nonempty))) :
    ∃ p : E → ℕ, (∀ e, p e ≤ 2) ∧ (∀ e ∉ D, 1 ≤ p e) ∧
      (∀ e ∈ star g u, p e = if e ∈ D then 0 else 2) ∧
      (∀ e ∈ D, p e = 0) ∧ (∀ e ∈ R, e ∉ D → p e = 2) ∧
      (∀ v, PairTriangle 3 p (M v) 2 ∧ PairTriangle 3 p (star g v \ M v) 2) ∧
      ∀ v, v ≠ u →
        (Odd (∑ e ∈ star g v, p e) ∨ ∀ e ∈ star g v, Even (p e)) ∧
        (v ∉ J → (∑ e ∈ M v, p e) ≠ ∑ e ∈ star g v \ M v, p e) := by
  have hc (v : V) (B : Finset E) (h : B = M v ∨ B = star g v \ M v) :
      B ⊆ star g v ∧ B.card = 2 := by
    rcases h with rfl|rfl
    · exact hm v
    exact ⟨sdiff_subset,by rw [card_sdiff (hm v).1,hg.degree,(hm v).2]⟩
  let p (e : E) := if e ∈ D then 0 else if e ∈ L then 1 else 2
  have hp (e) : p e ≤ 2 := by unfold p; split_ifs <;> decide
  have hhigh (e) (he : e ∈ star g u) : p e = if e ∈ D then 0 else 2 := by
    simp [p,disjoint_right.mp hL he]
  have ht (v : V) (B : Finset E) (h : B = M v ∨ B = star g v \ M v) :
      PairTriangle 3 p B 2 := by
    obtain ⟨hs,ht⟩ := hc v B h
    have hmin : 2 ≤ ∑ e ∈ B, p e := by
      by_cases ha : ∃ d ∈ B, d ∈ D
      · obtain ⟨d,hdb,hdd⟩ := ha
        have hex : ∃ e ∈ B, e ∉ D := by
          by_contra! hno
          have hsub : B ⊆ D := hno
          by_cases hv : v = u
          · subst v
            rcases h with rfl|rfl
            · exact hr hsub
            exact hr' hsub
          have := (card_le_card (subset_inter hsub hs)).trans (hd v hv)
          omega
        obtain ⟨e,he,he'⟩ := hex
        have heL : e ∉ L := by
          by_cases hv : v = u
          · subst v
            exact disjoint_right.mp hL (hs he)
          exact hmate v hv _ h d hdd hdb e he (fun h' => he' (h' ▸ hdd))
        exact le_trans (show 2 ≤ p e by simp [p,he',heL]) (single_le_sum (fun _ _ => Nat.zero_le _) he)
      push_neg at ha
      have := sum_le_sum (s := B) (f := fun _ => 1) (g := p)
        fun e he => by simp [p,ha e he]; split <;> decide
      simpa [ht] using this
    have hmax : (∑ e ∈ B, p e) ≤ 4 := by
      simpa [ht] using sum_le_card_nsmul B p 2 (fun e _ => hp e)
    refine ⟨hmin,by omega,fun e _ => ?_⟩
    have := hp e
    omega
  refine ⟨p,hp,fun e he => by simp [p,he]; split <;> decide,hhigh,
    fun e he => by simp [p,he],fun e he he' => by simp [p,he',disjoint_right.mp hR he],
    fun v => ⟨ht v _ (.inl rfl),ht v _ (.inr rfl)⟩,fun v hv => ?_⟩
  have hsum : (∑ e ∈ star g v, p e) + (L ∩ star g v).card + 2*(D ∩ star g v).card = 8 := by
    rw [inter_comm L,inter_comm D,← filter_mem_eq_inter,← filter_mem_eq_inter,
      card_filter,card_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
    have hrw : 8 = ∑ _ ∈ star g v, 2 := by simp [hg.degree]
    rw [hrw]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ D
    · simp [p,h,disjoint_right.mp hD h]
    by_cases k : e ∈ L <;> simp [p,h,k]
  have hab := sum_sdiff (f := p) (hm v).1
  rcases ho v hv with h|⟨h,k⟩
  · rw [Nat.odd_iff] at h
    exact ⟨.inl (by rw [Nat.odd_iff]; omega),fun _ => by omega⟩
  have hall (e) (he : e ∈ star g v) : Even (p e) := by
    have he' := disjoint_right.mp (disjoint_iff_inter_eq_empty.mpr h) he
    by_cases hd' : e ∈ D <;> simp [p,he',hd']
  refine ⟨.inr hall,fun hn => ?_⟩
  have h₁ := card_pos.mpr (k hn)
  have h₂ := hd v hv
  have h₃ := Finset.even_sum (s := M v) (f := p) (fun e he => hall e ((hm v).1 he))
  rw [h,card_empty] at hsum
  rw [Nat.even_iff] at h₃
  omega

/-- The two halves at each nonroot vertex have different totals. Each
pair or its complement has total different from three. -/
theorem odd_rates (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hd : D ⊆ star g u) (hD : D.Nonempty) (R : Finset E) (hcard : D.card + R.card ≤ 2)
    (hr : ¬ M u ⊆ D) (hr' : ¬ star g u \ M u ⊆ D) :
    ∃ p : E → ℕ, (∀ e, p e ≤ 2) ∧ (∀ e ∉ D, 1 ≤ p e) ∧
      (∀ e ∈ star g u, p e = if e ∈ D then 0 else 2) ∧
      (∀ e ∈ D, p e = 0) ∧ (∀ e ∈ R, e ∉ D → p e = 2) ∧
      (∀ v, PairTriangle 3 p (M v) 2 ∧ PairTriangle 3 p (star g v \ M v) 2) ∧
      ∀ v, v ≠ u →
        (Odd (∑ e ∈ star g v, p e) ∨ ∀ e ∈ star g v, Even (p e)) ∧
        (∑ e ∈ M v, p e) ≠ ∑ e ∈ star g v \ M v, p e := by
  obtain ⟨b,hb⟩ := forbidden_mates hl hg hm hd
  obtain ⟨L,hL,hmate,ho⟩ := odd_away hg hl h6 hn hd hD R hcard b (by
    intro d h v hv he
    by_cases h' : d ∈ M v
    · apply (hm v).1
      rw [hb d h v hv _ (.inl rfl) h']
      simp
    apply (show star g v \ M v ⊆ star g v from sdiff_subset)
    rw [hb d h v hv _ (.inr rfl) (mem_sdiff.mpr ⟨he,h'⟩)]
    simp)
  have hmate' (v : V) (hv : v ≠ u) (B : Finset E) (h : B = M v ∨ B = star g v \ M v)
      (d : E) (hdd : d ∈ D) (hdb : d ∈ B) (e : E) (he : e ∈ B) (he' : e ≠ d) : e ∉ L := by
    rw [hb d hdd v hv _ h hdb,mem_insert,mem_singleton] at he
    rw [he.resolve_left he']
    exact disjoint_right.mp hmate (mem_union_left _ (mem_image_of_mem b hdd))
  simpa only [not_mem_empty,not_false_eq_true,true_implies] using rates_of_odd (J := ∅) hg hm (fun v hv =>
    (card_le_card (inter_subset_inter hd (Subset.refl (star g v)))).trans
      (h6.simple hg hn _ _ hv.symm)) hr hr' hL (hmate.mono_right subset_union_right)
        (hL.mono_right hd) hmate' (by simpa only [not_mem_empty,not_false_eq_true,true_implies] using ho)

#print axioms odd_rates
end
end RailBridge.Paired
