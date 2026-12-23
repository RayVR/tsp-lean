import ManyPairs.Count
import TreeSigns
import ManyPairs.Frequencies

/-!
# Length bounds and search groups

In each row a marked pair meets the chosen edge set.
The missing one-edge groups can be doubled within the total budget.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)} {c : SearchGroup V E} {D : Finset E}

omit [Fintype V] [DecidableEq E] in
theorem star_lower [Nontrivial V] {k : ℕ} (hc : ∀ f, PathSubtour.Nonconstant f → k ≤ boundary g f)
    (v : V) : k ≤ (star g v).card := by
  obtain ⟨u,hu⟩ := exists_ne v
  have hk := hc (fun x => decide (x = v)) ⟨u,v,by simp [hu]⟩
  rw [star,card_filter]
  refine hk.trans_eq (sum_congr rfl fun e _ => ?_)
  simp only [jump,ne_eq,ite_not]

theorem priority_groups (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary g f) (r : V) (p : E → ℝ) :
    ∃ L, SearchGroups g r (univ.erase r) L ∧
      ∀ c ∈ L, ∀ e ∈ c.edges, p e ≤ p c.link := by
  apply search_priority hl p (not_mem_erase r univ)
  rw [insert_erase (mem_univ _)]
  intro v _ u _ f hf
  by_contra hn
  have hb := hc f ⟨v,u,hn⟩
  have hz : boundary g f = 0 :=
    sum_eq_zero fun e _ => by simp [jump,hf e (by simp)]
  omega

/-- A choice of one edge per group connects the graph. Parallel edges in two
different groups would give a connected set of fewer than n−1 edges. -/
theorem SpanningGroups.single_no_parallel (h : SpanningGroups g r (univ.erase r) L)
    {e : E} (he : e ∈ singles L) :
    ¬ ∃ d ∈ L.biUnion SearchGroup.edges, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap) := by
  obtain ⟨b,hb,hbe⟩ := mem_biUnion.mp he
  have hbe' : b.edges = {e} := by
    split at hbe
    · next hsize => exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hbe)
        (by rw [hsize,card_singleton])).symm
    exact (not_mem_empty _ hbe).elim
  rintro ⟨d,hdL,hd,hdg⟩
  obtain ⟨a,ha,had⟩ := mem_biUnion.mp hdL
  have hab : a ≠ b := fun eq => hd (mem_singleton.mp (hbe' ▸ (eq ▸ had : d ∈ b.edges) :
    d ∈ ({e} : Finset E)))
  let p (c : SearchGroup V E) := if c = a then d else c.link
  let T := (L.erase b).image p
  have ht : Connected g T := by
    intro f hf x y
    have hg' (c) (hc : c ∈ L) : ∃ t ∈ c.edges, f (g t).1 = f (g t).2 := by
      by_cases heq : c = b
      · subst c
        have hi := hf d (mem_image.mpr ⟨a,mem_erase.mpr ⟨hab,ha⟩,by simp [p]⟩)
        refine ⟨e,by simp [hbe'],?_⟩
        rcases hdg with h₁|h₂
        · rwa [h₁] at hi
        rw [h₂] at hi
        exact hi.symm
      refine ⟨p c,?_,hf _ (mem_image_of_mem p (mem_erase.mpr ⟨heq,hc⟩))⟩
      unfold p
      split
      · next hca => exact hca.symm ▸ had
      exact (h.incident c hc).1
    have hu (u) : f r = f u := by
      by_cases hru : u = r
      · rw [hru]
      exact h.connect f hg' u (mem_erase.mpr ⟨hru,mem_univ _⟩)
    exact (hu x).symm.trans (hu y)
  have hsize := (DoubleTree.rank_le ht).trans (card_image_le (s := L.erase b) (f := p))
  have heq := h.size
  rw [card_erase_of_mem (mem_univ _),card_univ] at heq
  exact (not_le.mpr (card_erase_lt_of_mem hb)) (heq.le.trans hsize)

#print axioms SpanningGroups.single_no_parallel

theorem repair_price {R : Finset E} (hd : Disjoint R D)
    (w z : E → ℝ) {a : ℝ} (hz : ∀ e, 0 ≤ z e)
    (hlo : ∀ e ∈ D, a ≤ w e + z e)
    (hhi : ∀ e ∈ R, 2 * w e ≤ 2 * a + z e) :
    2 * (∑ e ∈ R, w e) - (∑ e ∈ D, w e) ≤
      (∑ e, z e) + (2 * (R.card : ℝ) - D.card) * a := by
  have hu := sum_le_sum (s := R) hhi
  have hv := sum_le_sum (s := D) hlo
  have hadd : (∑ e ∈ R, z e) + ∑ e ∈ D, z e ≤ ∑ e, z e := by
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hz e)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hv
  linarith only [hu,hv,hadd]

#print axioms repair_price

/-- The price excess on a parallel edge costs no reserve.
The shortfall on a low-frequency edge costs its amount.
The excess on a singleton costs twice its amount. -/
theorem SearchGroups.price_reserve (h : SearchGroups g r (univ.erase r) L)
    (hd : Disjoint (singles L) D) {k : ℕ}
    (hs : 2 * (singles L).card + 2 ≤ D.card + k)
    (w z : E → ℝ) {a : ℝ} (ha : 0 ≤ a) (hz : ∀ e, 0 ≤ z e)
    (hlo : ∀ e ∈ D, a ≤ w e + z e)
    (hhi : ∀ e, 2 * w e ≤ 2 * a + z e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    2 * (∑ e ∈ singles L, w e) - (∑ e ∈ D, w e) + 2*a ≤ (∑ e, z e) + k*a := by
  have hb := repair_price hd w z hz hlo
    (fun e he => (hhi e).resolve_right (by
      rintro ⟨d,hde,hg⟩
      exact h.single_no_parallel he ⟨d,by rw [h.covers_all]; simp,hde,hg⟩))
  have hs' : 2 * ((singles L).card : ℝ) + 2 ≤ D.card + (k : ℝ) := by exact_mod_cast hs
  linarith only [hb,mul_le_mul_of_nonneg_right hs' ha]

#print axioms SearchGroups.price_reserve

theorem low_cost_row {R : Finset E} {q : ℕ} {X : Fin (3*q) → Finset E}
    (hq : 0 < q) (hd : Disjoint R D)
    (hc : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2))
    (w : E → ℝ) {a Z : ℝ}
    (hs : 2 * (∑ e ∈ R, w e) - (∑ e ∈ D, w e) + 2*a ≤ Z) :
    ∃ i, 3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) + 2*a ≤
      2 * (∑ e, w e) + Z := by
  letI : Nonempty (Fin (3*q)) := ⟨⟨0,by omega⟩⟩
  have hp := search_price hd w (fun e _ => hc e)
  have ha : (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) + 2*a)) ≤
      ∑ _i : Fin (3*q), (2 * (∑ e, w e) + Z) := by
    rw [sum_add_distrib,← mul_sum,hp,sum_const,sum_const,card_univ,Fintype.card_fin]
    simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) q)]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty ha
  exact ⟨i,hi⟩

#print axioms low_cost_row

/-- Repair excluded groups with their links and preserve the prescribed row frequencies. -/
theorem SpanningGroups.repaired_rows
    (h : SpanningGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary g f)
    (hd : SearchQuota g r L D) {A : Finset E} (hA : A ⊆ D)
    (M : ↥(L.filter fun c => 2 ≤ c.edges.card) → Finset E)
    (hm : ∀ j, M j ⊆ star g j.val.center \ D ∧ (M j).card = 2)
    (hdis : ∀ i j, i ≠ j → i.val.center = j.val.center → Disjoint (M i) (M j))
    (ht : ∀ j, M j ⊆ j.val.edges ∨
      j.val.edges.card + 1 = (star g j.val.center).card)
    (I : Finset ↥(L.filter fun c => 2 ≤ c.edges.card))
    (htwo : ∀ (f : V → Bool), boundary g f = 2 →
      ∀ e ∈ A, f (g e).1 = f (g e).2)
    (havoid : ∀ j, j ∉ I → ∀ f : V → Bool,
      (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ M j)
    (hthree : ∀ j, j ∉ I → ∀ e ∈ A, e ∉ M j → ∀ f : V → Bool,
      (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ insert e (M j)) :
    ∃ R : Finset E, R = singles L ∪ I.image (fun j => j.val.link) ∧ Disjoint R A ∧
      R.card ≤ (singles L).card + I.card ∧
      ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
        (∀ i, EvenState g (X i)) ∧
        (∀ i, Connected g (X i ∪ (R \ X i))) ∧
        ∀ e, (∑ i, if e ∈ X i then 1 else 0) =
          q * (if e ∈ A then 1 else 2) := by
  let J := L.filter fun c => 2 ≤ c.edges.card
  let K := {j : ↥J // j ∉ I}
  let R := singles L ∪ I.image fun j => j.val.link
  have hmK : ∀ j : K, M j.val ⊆ star g j.val.val.center ∧ (M j.val).card = 2 :=
    fun j => ⟨(hm j.val).1.trans sdiff_subset,(hm j.val).2⟩
  have hdisK : ∀ i j : K, i ≠ j → i.val.val.center = j.val.val.center →
      Disjoint (M i.val) (M j.val) := by
    intro i j hij
    exact hdis i.val j.val (fun heq => hij (Subtype.ext heq))
  obtain ⟨q,hq,X,he,hb,hs⟩ := many_pairs_small hl hc
    (fun j : K => j.val.val.center) (fun j : K => M j.val) hmK hdisK
    (fun e => if e ∈ A then 1 else 2) (fun e => by by_cases hi : e ∈ A <;> simp [hi])
    (fun f hf e he => if_neg fun ha => he (htwo f hf e ha))
    (fun j f => havoid j.val j.property f)
    (fun j f e he hf => if_neg fun ha => hthree j.val j.property e ha he f hf)
  have hRA : Disjoint R A := by
    change Disjoint (singles L ∪ I.image fun j => j.val.link) A
    rw [disjoint_union_left]
    refine ⟨(high_single hd).mono_right hA,?_⟩
    rw [disjoint_left]
    intro e heI heA
    obtain ⟨j,hj,rfl⟩ := mem_image.mp heI
    exact (hd j.val (mem_filter.mp j.property).1).1 (hA heA)
  refine ⟨R,rfl,hRA,?_,q,hq,X,he,?_,hb⟩
  · change (singles L ∪ I.image fun j => j.val.link).card ≤
      (singles L).card + I.card
    exact (card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans (le_refl I.card)) _)
  intro i f hf u v
  have hroot (x : V) : f r = f x := by
    by_cases hxr : x = r
    · rw [hxr]
    apply h.connect f
    · intro c hcL
      have hmember (e : E) (heR : e ∈ R) : e ∈ X i ∪ (R \ X i) := by
        by_cases heX : e ∈ X i
        · exact mem_union_left _ heX
        exact mem_union_right _ (mem_sdiff.mpr ⟨heR,heX⟩)
      by_cases hsize : 2 ≤ c.edges.card
      · let j : ↥J := ⟨c,mem_filter.mpr ⟨hcL,hsize⟩⟩
        by_cases hj : j ∈ I
        · refine ⟨c.link,(h.incident c hcL).1,hf c.link (hmember c.link ?_)⟩
          exact mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩)
        let k : K := ⟨j,hj⟩
        have hhit := pair_hit (D := X) (hm k.val).2
          (fun e heM => by
            rw [hb e,if_neg]
            exact fun heA => (mem_sdiff.mp ((hm k.val).1 heM)).2 (hA heA))
          (hs k) i
        have hgroup := mark_hit (CycleMidpoint.degree_even (he i) _)
          (h.incident c hcL).2 ((hm k.val).1.trans sdiff_subset) hhit (ht k.val)
        obtain ⟨e,hec⟩ := hgroup
        have heX := (mem_inter.mp hec).1
        have hec' := (mem_inter.mp hec).2
        exact ⟨e,hec',hf e (mem_union_left _ heX)⟩
      have hlink := (h.incident c hcL).1
      have hpos := card_pos.mpr ⟨c.link,hlink⟩
      have hone : c.edges.card = 1 := by omega
      refine ⟨c.link,hlink,hf c.link (hmember c.link ?_)⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨c,hcL,by simp [hone,hlink]⟩)
    exact mem_erase.mpr ⟨hxr,mem_univ x⟩
  exact (hroot u).symm.trans (hroot v)

#print axioms SpanningGroups.repaired_rows

/-- Every search group with two or more members meets each row.
An edge of A occurs in one third of the rows. Each other edge occurs in two thirds. -/
theorem SpanningGroups.many_rows
    (h : SpanningGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary g f)
    (hd : SearchQuota g r L D) {A : Finset E} (hA : A ⊆ D)
    (htwo : ∀ (f : V → Bool), boundary g f = 2 → ∀ e ∈ A, f (g e).1 = f (g e).2)
    (havoid : ∀ c ∈ L, 2 ≤ c.edges.card → ∀ (M : Finset E), M ⊆ star g c.center →
      M.card = 2 → ∀ f : V → Bool, (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ M)
    (hthree : ∀ c ∈ L, 2 ≤ c.edges.card → ∀ (M : Finset E), M ⊆ star g c.center →
      M.card = 2 → ∀ e ∈ A, e ∉ M → ∀ f : V → Bool,
      (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ insert e M) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧ (∀ i, Connected g (X i ∪ (singles L \ X i))) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ A then 1 else 2) := by
  obtain ⟨M,hm,hdis,ht⟩ := h.marks hd
  obtain ⟨R,hR,_,_,q,hq,X,he,hh,hb⟩ := h.repaired_rows hl hc hd hA M hm hdis ht ∅ htwo
    (fun j _ => havoid j.val (mem_filter.mp j.property).1 (mem_filter.mp j.property).2
      (M j) ((hm j).1.trans sdiff_subset) (hm j).2)
    (fun j _ => hthree j.val (mem_filter.mp j.property).1 (mem_filter.mp j.property).2
      (M j) ((hm j).1.trans sdiff_subset) (hm j).2)
  exact ⟨q,hq,X,he,by simpa [hR] using hh,hb⟩

#print axioms SpanningGroups.many_rows

/-- At vertices of degree at least three, at most one edge needs priority.
This edge can serve as the search link when its group has three or more edges. -/
theorem priority_cost [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary g f)
    (hex : ∃ v, 3 ≤ (star g v).card)
    (P : Finset E)
    (hi : ∀ u, 3 ≤ (star g u).card → (P ∩ star g u).card ≤ 1)
    (h2 : ∀ f, boundary g f = 2 → ∀ e, f (g e).1 ≠ f (g e).2 → e ∈ P)
    (h3 : ∀ (f : V → Bool) v (M : Finset E), M ⊆ star g v → M.card = 2 →
      ∀ e, e ∉ M → (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e M →
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) → e ∈ P)
    (w z : E → ℝ) {a : ℝ} (ha : 0 ≤ a) (hz : ∀ e, 0 ≤ z e)
    (hlo : ∀ e ∉ P, a ≤ w e + z e)
    (hhi : ∀ e, 2 * w e ≤ 2 * a + z e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*a ≤ 2 * (∑ e, w e) +
        ((∑ e, z e) + (∑ v, (4 - (star g v).card) : ℕ) * a) := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun v => (star g v).card) univ_nonempty
  obtain ⟨u,hu⟩ := hex
  have hroot := hu.trans (hv u (mem_univ _))
  obtain ⟨L,h,hp⟩ := priority_groups hl hc v (fun e => if e ∈ P then 1 else 0)
  obtain ⟨D,hd⟩ := h.low_many
  obtain ⟨A,hA,hvA,hr⟩ := h.three_reserve hl (star_lower hc) (fun x => hv x (mem_univ _)) hd
  have hhP (e : E) (he : e ∈ A) : e ∉ P := by
    intro heP
    obtain ⟨c,hc',hec⟩ := mem_biUnion.mp
      (show e ∈ L.biUnion SearchGroup.edges by rw [h.covers_all]; simp)
    have hcP : c.link ∈ P := by
      have hle := hp c hc' e hec
      by_contra hn
      norm_num [heP,hn] at hle
    have hpos := card_pos.mpr
      (show (D ∩ c.edges).Nonempty from ⟨e,mem_inter.mpr ⟨hA he,hec⟩⟩)
    have hh' := hd c hc'
    have hdeg : 3 ≤ (star g c.center).card := by
      have hq := hh'.2
      have := card_le_card (h.incident c hc').2
      split at hq <;> omega
    have hin := h.incident c hc'
    have hlink : e = c.link := card_le_one.mp (hi _ hdeg) e
      (mem_inter.mpr ⟨heP,hin.2 hec⟩) c.link (mem_inter.mpr ⟨hcP,hin.2 hin.1⟩)
    exact hh'.1 (hlink ▸ hA he)
  obtain ⟨q,hq,X,he,hh,hb⟩ := h.many_rows hl hc hd hA
    (fun f hf e he => Classical.byContradiction fun hn => hhP e he (h2 f hf e hn))
    (by
      intro c hcl hs M hm hM f hf
      have hdeg : 3 ≤ (star g c.center).card := by
        by_cases ha : c.center = v
        · rwa [ha]
        obtain ⟨_,_,hb⟩ := h.parent_outside hcl (mem_erase.mpr ⟨ha,mem_univ _⟩)
        have hpos := card_pos.mpr (show (star g c.center \ c.edges).Nonempty from ⟨_,hb⟩)
        rw [card_sdiff (h.incident c hcl).2] at hpos
        omega
      have h2c : boundary g f = 2 := by
        rw [← hf,card_filter] at hM
        simpa only [boundary,jump,ne_eq,ite_not] using hM
      have hsub : M ⊆ P ∩ star g c.center := subset_inter (fun e he => h2 f h2c e
        (mem_filter.mp (hf.symm ▸ he : e ∈ univ.filter fun a => f (g a).1 ≠ f (g a).2)).2) hm
      have ht := (card_le_card hsub).trans (hi _ hdeg)
      omega)
    (fun c hcl hs M hm hM e he hn f hf =>
      h.no_low_third hl hd hA hvA c hcl hs M hM e he hn f
        (fun x y hx hy => Classical.byContradiction fun hne =>
          hhP e he (h3 f c.center M hm hM e hn hf ⟨x,y,hx,hy,hne⟩)) hf)
  have hdis := (high_single hd).mono_right hA
  have hbudget := h.price_reserve hdis hr w z ha hz (fun e he => hlo e (hhP e he)) hhi
  obtain ⟨i,hcost⟩ := low_cost_row hq hdis hb w hbudget
  exact ⟨_,_,he i,hh i,hcost⟩

#print axioms priority_cost

/-- For minimum cut three, each three-edge cut must be a star or a matching.
A vertex of degree three costs one extra unit of the base price. -/
theorem mincut_three_cost [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (h3 : ∀ f, boundary g f = 3 → ∀ v : V,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star g v, jump (f (g e).1) (f (g e).2))
    (w z : E → ℝ) {a : ℝ} (ha : 0 ≤ a) (hz : ∀ e, 0 ≤ z e)
    (hlo : ∀ e, a ≤ w e + z e)
    (hhi : ∀ e, 2 * w e ≤ 2 * a + z e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*a ≤ 2 * (∑ e, w e) +
        ((∑ e, z e) + (univ.filter fun v => (star g v).card = 3).card * a) := by
  have hk : (∑ u, (4 - (star g u).card)) =
      (univ.filter fun u => (star g u).card = 3).card := by
    rw [card_filter]
    exact sum_congr rfl fun u _ => by have := star_lower hc u; split <;> omega
  rw [← hk]
  refine priority_cost g hl (fun f hn => le_trans (by decide) (hc f hn))
    ⟨Classical.arbitrary V,star_lower hc _⟩ ∅ (by simp) ?_ ?_ w z ha hz (fun e _ => hlo e) hhi
  · intro f hf e he
    have := hc f ⟨_,_,he⟩
    omega
  intro f u M hm hM e hn hf hdiff
  have h3c : boundary g f = 3 := by
    have hcard : boundary g f = (univ.filter fun a => f (g a).1 ≠ f (g a).2).card := by
      simp only [boundary,card_filter,ne_eq,jump,ite_not]
    rw [hcard,hf,card_insert_of_not_mem hn,hM]
  have ht := h3 f h3c u hdiff
  have hsub : ((univ \ star g u).filter fun a => f (g a).1 ≠ f (g a).2) ⊆ {e} := by
    intro a ha'
    obtain ⟨hmem,hh⟩ := mem_filter.mp ha'
    have hi : a ∈ insert e M := hf ▸ mem_filter.mpr ⟨mem_univ _,hh⟩
    exact mem_singleton.mpr ((mem_insert.mp hi).resolve_right fun hj =>
      (mem_sdiff.mp hmem).2 (hm hj))
  have hle := card_le_card hsub
  simp only [card_singleton,card_filter,ne_eq,ite_not] at hle
  unfold jump at ht
  omega

#print axioms mincut_three_cost

/-- On edges without a parallel copy, a price above the base price costs twice its excess.
On any edge a price below the base price costs the shortfall. -/
theorem mincut_four_cost [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (w z : E → ℝ) {a : ℝ} (ha : 0 ≤ a) (hz : ∀ e, 0 ≤ z e)
    (hlo : ∀ e, a ≤ w e + z e)
    (hhi : ∀ e, 2 * w e ≤ 2 * a + z e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*a ≤ 2 * (∑ e, w e) + ∑ e, z e := by
  have hc3 : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f :=
    fun f hf => le_trans (by decide) (hc f hf)
  have hnone : (univ.filter fun u => (star g u).card = 3) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro u _
    have := star_lower hc u
    omega
  have h := mincut_three_cost g hl hc3 (by
    rintro f he _ ⟨x,y,_,_,hxy⟩
    have := hc f ⟨x,y,hxy⟩
    omega) w z ha hz hlo hhi
  simpa only [hnone,card_empty,Nat.cast_zero,zero_mul,add_zero] using h

#print axioms mincut_four_cost

/-- A connected spanning even multigraph of length at most (2m − 2)/3.
The graph can have parallel edges and unequal degrees. -/
theorem mincut_four_length [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * (X.card + 2 * F.card) + 2 ≤ 2 * Fintype.card E := by
  obtain ⟨X,F,he,hh,hw⟩ := mincut_four_cost g hl hc (fun _ => 1) (fun _ => 0)
    (a := 1) (by norm_num) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun _ => Or.inl (by norm_num))
  simp only [sum_const,nsmul_eq_mul,mul_one,mul_zero,add_zero,card_univ] at hw
  exact ⟨X,F,he,hh,by exact_mod_cast hw⟩

#print axioms mincut_four_length

end
end RailBridge.Paired
