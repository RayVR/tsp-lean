import ForkGraph
import MarkedAtoms
import OddCutPoint
import QuarticWalkCost
import CycleMidpoint.Blocks

/-!
# A matching for one root comparison

In even order, select a perfect matching that contains a specified edge.
In odd order, remove the root and avoid three specified edges of the
smaller graph. The two new edges are among these three edges.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint CyclePorts
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {e f : E}

private theorem quarter_cover (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hn : Even (Fintype.card V)) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (F : I → Finset E),
      (∀ i v, (F i ∩ star g v).card = 1) ∧
      ∀ d, 4 * (univ.filter fun i => d ∈ F i).card = Fintype.card I := by
  have h := odd_cut_point g (by decide : 0 < 4) hl (hg.regular hl) fun y hy =>
    hg.cuts _ (odd_nonconstant hn y hy)
  obtain ⟨I,hI,hI',F,hF,hfreq⟩ := h.label_cover g (by decide) hl (hg.regular hl)
  refine ⟨I,hI,hI',F,fun i v => ?_,hfreq⟩
  obtain ⟨d,hd,honly⟩ := hF i v
  exact card_eq_one.mpr ⟨d,by
    ext b
    rw [mem_inter,star_iff hl,mem_singleton]
    exact ⟨honly b,fun h => h.symm ▸ hd⟩⟩

private theorem avoid_three (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hn : Even (Fintype.card V)) (a b c : E) :
    ∃ F : Finset E, (∀ v, (F ∩ star g v).card = 1) ∧ a ∉ F ∧ b ∉ F ∧ c ∉ F := by
  classical
  obtain ⟨I,hI,hI',F,hF,hfreq⟩ := quarter_cover hg hl hn
  let T (d) := univ.filter fun i => d ∈ F i
  have hp : (T a ∪ T b ∪ T c).card < Fintype.card I := by
    have h (d) : 4 * (T d).card = Fintype.card I := hfreq d
    have := Fintype.card_pos (α := I)
    have hu := card_union_le (T a) (T b)
    have hv := card_union_le (T a ∪ T b) (T c)
    have ha := h a
    have hb := h b
    have hc := h c
    omega
  have hn' : ¬ (univ : Finset I) ⊆ T a ∪ T b ∪ T c := by
    intro h
    exact (not_le.mpr hp) (by simpa using card_le_card h)
  obtain ⟨i,_,hi⟩ := not_subset.mp hn'
  simp only [T,mem_union,mem_filter,mem_univ,true_and,not_or] at hi
  exact ⟨F i,hF i,hi.1.1,hi.1.2,hi.2⟩

private theorem matching_away (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (ho : Odd (Fintype.card V))
    (u : V) (f : E) :
    ∃ N : Finset E, f ∉ N ∧ ∀ v, (N ∩ star g v).card = if v = u then 0 else 1 := by
  obtain ⟨p,hp,hi⟩ := number_star _ (hg.degree u)
  obtain ⟨a,ha⟩ := arms_of_simple (h6.simple hg hn) hp hi
  have he : Even (Fintype.card (Rest u)) := by
    rw [Nat.even_iff]
    simp only [Rest,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨M,hM,h₁,h₂,h₃⟩ := avoid_three (ha.quartic hl hg h6) (ha.loopless hl) he
    (.inl false) (.inl true) (collapse g u p f)
  let N := univ.filter fun d => collapse g u p d ∈ M
  refine ⟨N,by simp [N,h₃],fun v => ?_⟩
  by_cases hv : v = u
  · subst v
    rw [if_pos rfl,card_eq_zero]
    apply eq_empty_of_forall_not_mem
    intro d hd
    obtain ⟨hd',hd⟩ := mem_inter.mp hd
    rw [← hi] at hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    have h := (mem_filter.mp hd').2
    rw [ha.at_arm] at h
    cases hy : decide (i = 2 ∨ i = 3) <;> rw [hy] at h
    · exact h₁ h
    exact h₂ h
  let w : Rest u := ⟨v,hv⟩
  rw [if_neg hv,← card_image_of_injOn ((ha.local_inj hl w).mono
    (show (↑(N ∩ star g v) : Set E) ⊆ ↑(star g w.val) from fun _ h => (mem_inter.mp h).2))]
  refine Eq.trans ?_ (hM w)
  rw [← ha.local_image hl w]
  congr 1
  ext d
  simp only [mem_image,mem_inter,N,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨x,⟨h,h'⟩,he⟩ => ⟨he ▸ h,x,h',he⟩,fun ⟨h,x,h',he⟩ =>
    ⟨x,⟨he.symm ▸ h,h'⟩,he⟩⟩

omit [Fintype V] in
private theorem covered_count (hl : ∀ e, (g e).1 ≠ (g e).2)
    {M : Finset E} (hm : ∀ v, (M ∩ star g v).card ≤ 1) :
    (vertices g M).card = 2 * M.card := by
  have he (v) (hv : v ∈ vertices g M) : (M ∩ star g v).card = 1 :=
    le_antisymm (hm v) (card_pos.mpr ((vertex_iff hl).mp hv))
  simpa only [sum_congr rfl he,sum_const,smul_eq_mul,mul_one] using sum_degrees hl M

/-- The matching contains d. It omits a and all root edges other than d.
At most two nonroot vertices can lack an incident matching edge. -/
theorem comparison_matching (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (u : V) (d a : E)
    (ha : d ≠ a) (hu : d ∈ star g u ∨ a ∈ star g u) :
    ∃ M : Finset E, d ∈ M ∧ a ∉ M ∧ (∀ v, (M ∩ star g v).card ≤ 1) ∧
      (∀ b ∈ star g u, b ∈ M → b = d) ∧
      Fintype.card V ≤ 2 * M.card + (if d ∈ star g u then if a ∈ star g u then 1 else 2 else 3) ∧
      ∃ J : Finset V, J.card ≤ 2 ∧ ∀ v, v ≠ u → v ∉ J → (M ∩ star g v).Nonempty := by
  have hex : ∃ M : Finset E, d ∈ M ∧ a ∉ M ∧ (∀ v, (M ∩ star g v).card ≤ 1) ∧
      (∀ b ∈ star g u, b ∈ M → b = d) ∧
      Fintype.card V ≤ 2 * M.card + (if d ∈ star g u then if a ∈ star g u then 1 else 2 else 3) := by
    rcases Nat.even_or_odd (Fintype.card V) with he|ho
    · obtain ⟨I,hI,hI',F,hF,hfreq⟩ := quarter_cover hg hl he
      have hd := hfreq d
      have := Fintype.card_pos (α := I)
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun j => d ∈ F j).card by omega)
      let N := F i
      have hN : d ∈ N := (mem_filter.mp hi).2
      have hsize : Fintype.card V = 2 * N.card := by
        have hfull : vertices g N = univ :=
          eq_univ_of_forall fun v => (vertex_iff hl).mpr (card_pos.mp (by rw [hF i]; decide))
        simpa [hfull] using covered_count hl (M := N) fun v => (hF i v).le
      by_cases h : d ∈ star g u
      · refine ⟨N.erase a,mem_erase.mpr ⟨ha,hN⟩,not_mem_erase _ _,
          fun v => le_trans (card_le_card (inter_subset_inter_right (erase_subset _ _)))
            (hF i v).le,fun b hb h' => ?_,?_⟩
        · exact card_le_one.mp (hF i u).le _ (mem_inter.mpr ⟨mem_of_mem_erase h',hb⟩) _
            (mem_inter.mpr ⟨hN,h⟩)
        rw [if_pos h]
        split
        next has =>
          have hna : a ∉ N := fun h' => ha (card_le_one.mp (hF i u).le _
            (mem_inter.mpr ⟨hN,h⟩) _ (mem_inter.mpr ⟨h',has⟩))
          rw [erase_eq_of_not_mem hna]
          omega
        have := pred_card_le_card_erase (s := N) (a := a)
        omega
      let R := N ∩ star g u
      refine ⟨N \ R,mem_sdiff.mpr ⟨hN,fun hr => h (mem_inter.mp hr).2⟩,?_,
        fun v => le_trans (card_le_card (inter_subset_inter_right sdiff_subset))
          (hF i v).le,?_,?_⟩
      · exact fun hm => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(mem_sdiff.mp hm).1,hu.resolve_left h⟩)
      · exact fun b hb hm => ((mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(mem_sdiff.mp hm).1,hb⟩)).elim
      have hr : R.card = 1 := hF i u
      have := card_sdiff_add_card_eq_card (show R ⊆ N from inter_subset_left)
      rw [if_neg h]
      omega
    obtain ⟨N,hna,hN⟩ := matching_away hg hl h6 hn ho u a
    have hn' (v) : (N ∩ star g v).card ≤ 1 := by rw [hN]; split <;> decide
    have hno (b) (hb : b ∈ star g u) : b ∉ N := by
      intro hm
      have h := card_pos.mpr (show (N ∩ star g u).Nonempty from ⟨b,mem_inter.mpr ⟨hm,hb⟩⟩)
      simp [hN] at h
    have hsize : Fintype.card V = 2 * N.card + 1 := by
      have hfull : vertices g N = univ.erase u := by
        ext v
        rw [vertex_iff hl,← card_pos,hN]
        by_cases h : v = u <;> simp [h]
      have h := covered_count hl hn'
      rw [hfull,card_erase_of_mem (mem_univ u),card_univ] at h
      omega
    let R := (N ∩ star g (g d).1) ∪ (N ∩ star g (g d).2)
    have hR : R ⊆ N := union_subset inter_subset_left inter_subset_left
    have hit (b v) (hb : b ∈ star g v) (hd : d ∈ star g v) (hn : b ∈ N) : b ∈ R := by
      rcases (star_iff hl).mp hd with rfl|rfl
      · exact mem_union_left _ (mem_inter.mpr ⟨hn,hb⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨hn,hb⟩)
    have hnd : d ∉ N \ R := by
      have h : d ∈ star g (g d).1 := (star_iff hl).mpr (.inl rfl)
      exact fun h' => (mem_sdiff.mp h').2 (hit _ _ h h (mem_sdiff.mp h').1)
    refine ⟨insert d (N \ R),mem_insert_self _ _,by simp [ha.symm,hna],?_,?_,?_⟩
    · intro v
      rw [card_le_one]
      intro b hb c hc
      obtain ⟨hb,hb'⟩ := mem_inter.mp hb
      obtain ⟨hc,hc'⟩ := mem_inter.mp hc
      rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hc with rfl|hc
      · rfl
      · exact ((mem_sdiff.mp hc).2 (hit _ _ hc' hb' (mem_sdiff.mp hc).1)).elim
      · exact ((mem_sdiff.mp hb).2 (hit _ _ hb' hc' (mem_sdiff.mp hb).1)).elim
      exact card_le_one.mp (hn' v) _ (mem_inter.mpr ⟨(mem_sdiff.mp hb).1,hb'⟩)
        _ (mem_inter.mpr ⟨(mem_sdiff.mp hc).1,hc'⟩)
    · exact fun b hb hm => (mem_insert.mp hm).resolve_right fun h => hno b hb (mem_sdiff.mp h).1
    rw [card_insert_of_not_mem hnd]
    have h₁ : R.card ≤ (N ∩ star g (g d).1).card + (N ∩ star g (g d).2).card := card_union_le ..
    rw [hN,hN] at h₁
    have h₂ := card_sdiff_add_card_eq_card hR
    by_cases hv : (g d).1 = u <;> by_cases hw : (g d).2 = u <;>
      simp only [star_iff hl,hv,hw,↓reduceIte,or_true,true_or,false_or] at h₁ ⊢ <;>
      (first | omega | split <;> omega)
  obtain ⟨M,hd,ha',hm,hr,hsize⟩ := hex
  let J := (insert u (vertices g M))ᶜ
  refine ⟨M,hd,ha',hm,hr,hsize,J,?_,fun v _ hv => (vertex_iff hl).mp ?_⟩
  · have h := covered_count hl hm
    unfold J
    rw [card_compl]
    split at hsize
    next hdu =>
      rw [insert_eq_of_mem ((vertex_iff hl).mpr ⟨_,mem_inter.mpr ⟨hd,hdu⟩⟩)]
      split at hsize <;> omega
    next hdu =>
      have hu' : u ∉ vertices g M := by
        intro hv
        obtain ⟨b,hb⟩ := (vertex_iff hl).mp hv
        have he := (mem_inter.mp hb).2
        exact hdu (hr b he (mem_inter.mp hb).1 ▸ he)
      rw [card_insert_of_not_mem hu']
      omega
  simpa [J,‹v ≠ u›] using hv

#print axioms comparison_matching

/-- Add a specified root edge. Delete the old matching edge at its
other endpoint. The root can now have two specified edges. -/
private theorem add_root_edge (hl : ∀ e, (g e).1 ≠ (g e).2)
    {M : Finset E} (hm : ∀ v, (M ∩ star g v).card ≤ 1) (hf : f ∈ M)
    (hs : Fintype.card V ≤ 2 * M.card + if f ∈ star g u then 1 else 2)
    {b : E} (hb : b ∈ star g u)
    (hbf : ∀ v, v ≠ u → b ∈ star g v → f ∉ star g v)
    (hr : ∀ d ∈ star g u, d ∈ M → d = f ∨ d = b) :
    ∃ N : Finset E, {f,b} ⊆ N ∧
      (∀ d ∈ star g u, d ∈ N → d ∈ ({f,b} : Finset E)) ∧
      (∀ v, v ≠ u → (N ∩ star g v).card ≤ 1) ∧
      ∃ J : Finset V, J.card ≤ 2 ∧ ∀ v, v ≠ u → v ∉ J → (N ∩ star g v).Nonempty := by
  obtain ⟨v,hv,hbv,huv⟩ :
      ∃ v, v ≠ u ∧ b ∈ star g v ∧ ∀ x, x ≠ u → b ∈ star g x → x = v := by
    rcases (star_iff hl).mp hb with h|h
    · exact ⟨_,(hl b).symm.trans_eq h,(star_iff hl).mpr (.inr rfl),fun x hx h' =>
        ((star_iff hl).mp h' |>.resolve_left fun k => hx (k.symm.trans h)).symm⟩
    exact ⟨_,(hl b).trans_eq h,(star_iff hl).mpr (.inl rfl),fun x hx h' =>
      ((star_iff hl).mp h' |>.resolve_right fun k => hx (k.symm.trans h)).symm⟩
  let R := M \ star g v
  have hR (x) : (R ∩ star g x).card ≤ 1 :=
    (card_le_card (inter_subset_inter_right sdiff_subset)).trans (hm x)
  have hfr : f ∈ R := mem_sdiff.mpr ⟨hf,hbf v hv hbv⟩
  let N := insert b R
  let J := (insert u (insert v (vertices g R)))ᶜ
  refine ⟨N,by simp [N,insert_subset_iff,hfr],?_,?_,J,?_,?_⟩
  · intro d hd h
    rcases mem_insert.mp h with rfl|h
    · simp
    simpa using hr d hd (mem_sdiff.mp h).1
  · intro x hx
    by_cases hx' : x = v
    · refine (card_le_card ?_).trans (card_singleton b).le
      intro d hd
      obtain ⟨hd,hd'⟩ := mem_inter.mp hd
      exact mem_singleton.mpr ((mem_insert.mp hd).resolve_right fun h =>
        (mem_sdiff.mp h).2 (hx' ▸ hd'))
    refine (card_le_card ?_).trans (hR x)
    intro d hd
    obtain ⟨hd,hd'⟩ := mem_inter.mp hd
    exact mem_inter.mpr ⟨(mem_insert.mp hd).resolve_left fun h =>
      hx' (huv x hx (h ▸ hd')),hd'⟩
  · have hcard := covered_count hl hR
    have hsize : R.card + (M ∩ star g v).card = M.card := card_sdiff_add_card_inter _ _
    have := hm v
    have hnv : v ∉ vertices g R := by
      intro h
      obtain ⟨d,hd⟩ := (vertex_iff hl).mp h
      exact (mem_sdiff.mp (mem_inter.mp hd).1).2 (mem_inter.mp hd).2
    unfold J
    rw [card_compl]
    split at hs
    next h =>
      rw [insert_eq_of_mem (mem_insert_of_mem
        ((vertex_iff hl).mpr ⟨_,mem_inter.mpr ⟨hfr,h⟩⟩)),card_insert_of_not_mem hnv]
      omega
    next h =>
      have hu : u ∉ vertices g R := by
        intro h'
        obtain ⟨d,hd⟩ := (vertex_iff hl).mp h'
        obtain ⟨hd,hd'⟩ := mem_inter.mp hd
        rcases hr d hd' (mem_sdiff.mp hd).1 with rfl|rfl
        · exact h hd'
        exact (mem_sdiff.mp hd).2 hbv
      rw [card_insert_of_not_mem (by simp [hv.symm,hu]),card_insert_of_not_mem hnv]
      omega
  intro x hx hj
  by_cases h : x = v
  · exact ⟨b,mem_inter.mpr ⟨mem_insert_self _ _,h.symm ▸ hbv⟩⟩
  have hR' : x ∈ vertices g R := by simpa [J,hx,h] using hj
  exact (vertex_iff hl).mp (vertices_mono (subset_insert _ _) hR')

/-- Omit f in every test. A second omitted edge at the root can enforce
the required root states. Away from the root, the low edges form a matching. -/
theorem pinned_matching (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (he : e ∈ star g u) (hef : e ≠ f) {B : Finset E}
    (hm : B ⊆ star g u) (hb : B.card = 2) (s : Fin 4) :
    ∃ D N : Finset E, D ⊆ N ∧ f ∈ D ∧ e ∉ D ∧
      D.card = (if (f ∈ star g u ↔ s = 0) then 1 else 2) ∧
      (∀ d ∈ star g u, d ∈ N → d ∈ D) ∧
      (∀ v, v ≠ u → (N ∩ star g v).card ≤ 1) ∧
      (¬ B ⊆ D) ∧ (¬ star g u \ B ⊆ D) ∧
      ((star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
        s ≠ 0 ∧ (star g u ∩ D).card = 2) ∧
      ∃ J : Finset V, J.card ≤ 2 ∧ ∀ v, v ≠ u → v ∉ J → (N ∩ star g v).Nonempty := by
  have hb' : (star g u \ B).card = 2 := by rw [card_sdiff hm,hg.degree,hb]
  by_cases h : f ∈ star g u ↔ s = 0
  · obtain ⟨N,hf,_,hN,hr,_,hJ⟩ :=
      comparison_matching hg hl h6 hn u f e hef.symm (.inr he)
    refine ⟨{f},N,singleton_subset_iff.mpr hf,by simp,by simp [hef],by rw [card_singleton,if_pos h],
      fun d hd h' => mem_singleton.mpr (hr _ hd h'),fun v _ => hN v,?_,?_,.inl ?_,hJ⟩
    · intro h'
      have := card_le_card h'
      rw [hb,card_singleton] at this
      omega
    · intro h'
      have := card_le_card h'
      rw [hb',card_singleton] at this
      omega
    by_cases hs : s = 0
    · simp [hs,h.mpr hs]
    simp [hs,mt h.mp hs]
  obtain ⟨b,hb₀,N,hbf,hbe,hsub,hr,hN,hJ,hhalf⟩ :
      ∃ b ∈ star g u, ∃ N : Finset E, f ≠ b ∧ e ≠ b ∧ {f,b} ⊆ N ∧
        (∀ d ∈ star g u, d ∈ N → d ∈ ({f,b} : Finset E)) ∧
        (∀ v, v ≠ u → (N ∩ star g v).card ≤ 1) ∧
        (∃ J : Finset V, J.card ≤ 2 ∧ ∀ v, v ≠ u → v ∉ J → (N ∩ star g v).Nonempty) ∧
        (f ∈ star g u → (f ∈ B ↔ b ∉ B)) := by
    by_cases hf : f ∈ star g u
    · obtain ⟨M,hf',_,hM,hr,hs,_⟩ :=
        comparison_matching hg hl h6 hn u f e hef.symm (.inr he)
      let T := if f ∈ B then star g u \ B else B
      have hT : T ⊆ star g u ∧ T.card = 2 := by
        unfold T
        split
        · exact ⟨sdiff_subset,hb'⟩
        exact ⟨hm,hb⟩
      obtain ⟨b,hb₀,hbe⟩ := exists_mem_not_mem_of_card_lt_card
        (show ({e} : Finset E).card < T.card by rw [card_singleton,hT.2]; decide)
      have hbu := hT.1 hb₀
      have hbf : f ≠ b := by
        rintro rfl
        by_cases h' : f ∈ B <;> simp [T,h'] at hb₀
      obtain ⟨N,hsub,hr',hN,hJ⟩ := add_root_edge hl hM hf'
        (by simpa [hf,he] using hs) hbu (fun v hv hb' hf' =>
          hbf (card_le_one.mp (h6.simple hg hn u v hv.symm)
            _ (mem_inter.mpr ⟨hf,hf'⟩) _ (mem_inter.mpr ⟨hbu,hb'⟩)))
        (fun d hd h' => .inl (hr _ hd h'))
      refine ⟨b,hbu,N,hbf,Ne.symm (mt mem_singleton.mpr hbe),hsub,hr',hN,hJ,fun _ => ?_⟩
      by_cases h' : f ∈ B <;> simp [T,h'] at hb₀ ⊢ <;> tauto
    obtain ⟨M,hf',he',hM,_,hs,_⟩ := comparison_matching hg hl h6 hn (g f).1 f e hef.symm
      (.inl ((star_iff hl).mpr (.inl rfl)))
    have hsize : Fintype.card V ≤ 2 * M.card + 2 := by
      rw [if_pos (show f ∈ star g (g f).1 from (star_iff hl).mpr (.inl rfl))] at hs
      split at hs <;> omega
    obtain ⟨b,hb₀,hbe,hfar,hr⟩ : ∃ b ∈ star g u, e ≠ b ∧
        (∀ v, v ≠ u → b ∈ star g v → f ∉ star g v) ∧
        (∀ d ∈ star g u, d ∈ M → d = f ∨ d = b) := by
      by_cases hu : (M ∩ star g u).Nonempty
      · obtain ⟨b,hb₀⟩ := hu
        obtain ⟨hb',hbu⟩ := mem_inter.mp hb₀
        exact ⟨b,hbu,fun h => he' (h.symm ▸ hb'),fun v _ hb hf'₁ =>
          hf (card_le_one.mp (hM v) _ (mem_inter.mpr ⟨hb',hb⟩) _
            (mem_inter.mpr ⟨hf',hf'₁⟩) ▸ hbu),fun _ hd h' =>
              .inr (card_le_one.mp (hM u) _ (mem_inter.mpr ⟨h',hd⟩) _ hb₀)⟩
      let Z := insert e (star g u ∩ star g (g f).1 ∪ star g u ∩ star g (g f).2)
      have hz : Z.card < (star g u).card := by
        have h₁ : u ≠ (g f).1 := fun h => hf ((star_iff hl).mpr (.inl h.symm))
        have h₂ : u ≠ (g f).2 := fun h => hf ((star_iff hl).mpr (.inr h.symm))
        have := card_insert_le e (star g u ∩ star g (g f).1 ∪ star g u ∩ star g (g f).2)
        have := card_union_le (star g u ∩ star g (g f).1) (star g u ∩ star g (g f).2)
        have := h6.simple hg hn u _ h₁
        have := h6.simple hg hn u _ h₂
        unfold Z
        rw [hg.degree]
        omega
      obtain ⟨b,hbu,hb'⟩ := exists_mem_not_mem_of_card_lt_card hz
      simp [Z,hbu] at hb'
      refine ⟨b,hbu,Ne.symm hb'.1,?_,fun d hd h' => (hu ⟨d,mem_inter.mpr ⟨h',hd⟩⟩).elim⟩
      intro v _ hb hf'
      rcases (star_iff hl).mp hf' with rfl|rfl
      · exact hb'.2.1 hb
      exact hb'.2.2 hb
    obtain ⟨N,hsub,hr',hN,hJ⟩ := add_root_edge hl hM hf' (by rwa [if_neg hf]) hb₀ hfar hr
    exact ⟨b,hb₀,N,fun h' => hf (h'.symm ▸ hb₀),hbe,hsub,hr',hN,hJ,fun h => (hf h).elim⟩
  have hD : ({f,b} : Finset E).card = 2 := card_pair hbf
  refine ⟨{f,b},N,hsub,by simp,by simp [hef,hbe],by rw [if_neg h,hD],hr,hN,?_,?_,?_,hJ⟩
  · intro h'
    have heq := eq_of_subset_of_card_le h' (by rw [hb,hD])
    have hf : f ∈ B := heq.symm ▸ mem_insert_self _ _
    exact (hhalf (hm hf) |>.mp hf) (heq.symm ▸ by simp)
  · intro h'
    have heq := eq_of_subset_of_card_le h' (by rw [hb',hD])
    have hf := mem_sdiff.mp (show f ∈ star g u \ B by rw [heq]; simp)
    have hb'' := mem_sdiff.mp (show b ∈ star g u \ B by rw [heq]; simp)
    exact hf.2 ((hhalf hf.1).mpr hb''.2)
  by_cases hf : f ∈ star g u
  · exact .inr ⟨fun hs => h (iff_of_true hf hs),by
      rw [inter_eq_right.mpr (by simp [insert_subset_iff,hf,hb₀]),hD]⟩
  have hs : s = 0 := not_not.mp fun h' => h (iff_of_false hf h')
  have hroot : star g u ∩ {f,b} = {b} := by
    ext a
    by_cases h : a = f <;> simp [h,hbf,hf]
    exact fun h => h.symm ▸ hb₀
  exact .inl (by rw [hroot,card_singleton,if_pos hs])

#print axioms pinned_matching
end
end RailBridge.Paired
