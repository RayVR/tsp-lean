import ManyPairs.LocalCost

/-!
# The total charge at the search vertices

Each nonroot center has at most one group of two or more edges.
The root has at most two such groups, and two root groups both have size two.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)}
    {y : E → ℝ} {D : Finset E}

/-- Center charges use each vertex charge once, with at most two more units at the root. -/
theorem SearchGroups.sum_center_charge
    (h : SearchGroups g r (univ.erase r) L)
    (hd : ∀ v, (star g v).card ≤ 4)
    (Q : ↥(L.filter fun c => 2 ≤ c.edges.card) → ℝ) (z : V → ℝ)
    (hz : ∀ v, 0 ≤ z v)
    (hq : ∀ j, Q j ≤ z j.val.center + (if j.val.center = r then 1 else 0))
    (hr : ∀ j, j.val.center = r → j.val.edges.card = 2 → Q j ≤ z r / 2 + 1) :
    (∑ j, Q j) ≤ (∑ v, z v) + 2 := by
  let J := ↥(L.filter fun c => 2 ≤ c.edges.card)
  let F (v : V) := (univ : Finset J).filter fun j => j.val.center = v
  have hmem (v) (j : J) (hj : j ∈ F v) :
      j.val ∈ L ∧ 2 ≤ j.val.edges.card ∧ j.val.center = v := by
    have hjv := (mem_filter.mp hj).2
    obtain ⟨hjL, hjcard⟩ := mem_filter.mp j.property
    exact ⟨hjL, hjcard, hjv⟩
  have hblocks (v) : (F v : Set J).PairwiseDisjoint fun j => j.val.edges := by
    intro i hi j hj hij
    have hine : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    exact h.blocks (hmem v i hi).1 (hmem v j hj).1 hine
  have hfiber_two (v) : (F v).card ≤ 2 := by
    have hsub : (F v).biUnion (fun j => j.val.edges) ⊆ star g v := by
      intro e he
      obtain ⟨j, hj, hje⟩ := mem_biUnion.mp he
      rw [← (hmem v j hj).2.2]
      exact (h.incident j.val (hmem v j hj).1).2 hje
    have hcard : ∑ j ∈ F v, j.val.edges.card ≤ (star g v).card := by
      rw [← card_biUnion (hblocks v)]
      exact card_le_card hsub
    have hlower : 2 * (F v).card ≤ ∑ j ∈ F v, j.val.edges.card := by
      calc
        2 * (F v).card = ∑ _j ∈ F v, 2 := by simp [mul_comm]
        _ ≤ ∑ j ∈ F v, j.val.edges.card :=
          sum_le_sum fun j hj => (hmem v j hj).2.1
    have hv4 := hd v
    omega
  have hfiber_one (v) (hvr : v ≠ r) : (F v).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    apply Classical.byContradiction
    intro hij
    have hiL := (hmem v i hi).1
    have hjL := (hmem v j hj).1
    obtain ⟨a, ha, hav, halink⟩ := h.parent v (mem_erase.mpr ⟨hvr, mem_univ v⟩)
    have hai : a ≠ i.val := fun he => hav (by rw [he, (hmem v i hi).2.2])
    have haj : a ≠ j.val := fun he => hav (by rw [he, (hmem v j hj).2.2])
    have hijv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have hli : a.link ∉ i.val.edges := fun he =>
      disjoint_left.mp (h.blocks ha hiL hai) (h.incident a ha).1 he
    have hlj : a.link ∉ j.val.edges := fun he =>
      disjoint_left.mp (h.blocks ha hjL haj) (h.incident a ha).1 he
    have hdij := h.blocks hiL hjL hijv
    have hdu : Disjoint (i.val.edges ∪ j.val.edges) {a.link} := by
      rw [disjoint_singleton_right]
      intro he
      rcases mem_union.mp he with he | he
      · exact hli he
      · exact hlj he
    have hsub : (i.val.edges ∪ j.val.edges) ∪ {a.link} ⊆ star g v := by
      apply union_subset
      · exact union_subset
          (by rw [← (hmem v i hi).2.2]; exact (h.incident i.val hiL).2)
          (by rw [← (hmem v j hj).2.2]; exact (h.incident j.val hjL).2)
      exact singleton_subset_iff.mpr halink
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdu, card_union_of_disjoint hdij, card_singleton] at hc
    have hi2 := (hmem v i hi).2.1
    have hj2 := (hmem v j hj).2.1
    have hv4 := hd v
    omega
  have hlocal (v) : ∑ j ∈ F v, Q j ≤ z v + if v = r then 2 else 0 := by
    by_cases hvr : v = r
    · subst v
      have hc := hfiber_two r
      interval_cases hcard : (F r).card
      · rw [card_eq_zero.mp hcard]
        simp
        linarith [hz r]
      · obtain ⟨j, hj⟩ := card_eq_one.mp hcard
        rw [hj, sum_singleton]
        have hjr := (hmem r j (by rw [hj]; simp)).2.2
        have hqj := hq j
        rw [hjr, if_pos rfl] at hqj
        simp only [if_pos rfl, ite_true]
        linarith
      · obtain ⟨i, j, hij, hf⟩ := card_eq_two.mp hcard
        have hiF : i ∈ F r := by rw [hf]; simp
        have hjF : j ∈ F r := by rw [hf]; simp
        have hiL := (hmem r i hiF).1
        have hjL := (hmem r j hjF).1
        have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
        have hsub : i.val.edges ∪ j.val.edges ⊆ star g r := by
          exact union_subset
            (by rw [← (hmem r i hiF).2.2]; exact (h.incident i.val hiL).2)
            (by rw [← (hmem r j hjF).2.2]; exact (h.incident j.val hjL).2)
        have hc' := card_le_card hsub
        rw [card_union_of_disjoint (h.blocks hiL hjL hne)] at hc'
        have hi2 : i.val.edges.card = 2 := by
          have := (hmem r i hiF).2.1
          have := (hmem r j hjF).2.1
          have := hd r
          omega
        have hj2 : j.val.edges.card = 2 := by
          have := (hmem r i hiF).2.1
          have := (hmem r j hjF).2.1
          have := hd r
          omega
        rw [hf, sum_pair hij]
        have hir := (hmem r i hiF).2.2
        have hjr := (hmem r j hjF).2.2
        simp only [if_pos rfl, ite_true]
        linarith [hr i hir hi2, hr j hjr hj2]
    · have hc := hfiber_one v hvr
      interval_cases hcard : (F v).card
      · rw [card_eq_zero.mp hcard]
        simp [hvr]
        exact hz v
      · obtain ⟨j, hj⟩ := card_eq_one.mp hcard
        rw [hj, sum_singleton]
        have hjv := (hmem v j (by rw [hj]; simp)).2.2
        have hjr : j.val.center ≠ r := by simpa [hjv] using hvr
        simpa [hjv, hvr, hjr] using hq j
  calc
    (∑ j, Q j) = ∑ v, ∑ j ∈ F v, Q j := by
      rw [sum_fiberwise (univ : Finset ↥(L.filter fun c => 2 ≤ c.edges.card))
        (fun j => j.val.center) Q]
    _ ≤ ∑ v, (z v + if v = r then 2 else 0) := sum_le_sum fun v _ => hlocal v
    _ = (∑ v, z v) + 2 := by
      rw [sum_add_distrib]
      simp

#print axioms SearchGroups.sum_center_charge

/-- Each required edge costs one unit. Each additional repair link costs two. -/
theorem SearchGroups.cover_charge
    (h : SearchGroups g r (univ.erase r) L)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hdeg : ∀ v, 2 ≤ ∑ e ∈ star g v, y e)
    (hb : ∀ v, (star g v).card = 4 → ∀ e ∈ star g v, ∀ l ∈ star g v, e ≠ l →
      y e ≤ y l → 4 * y e + 1 ≤ 2 * ∑ a ∈ star g v, y a)
    (hp : ∀ c ∈ L, ∀ e ∈ c.edges, y e ≤ y c.link)
    (hq : SearchQuota g r L D) {A : Finset E} (hA : A ⊆ D)
    (hr : (star g r).card = 3 → A = ∅)
    (Q : ↥(L.filter fun c => 2 ≤ c.edges.card) → Finset E)
    (hcQ : ∀ j, (Q j).card ≤ 1)
    (hvQ : ∀ j, ∀ e ∈ Q j, 2 * (1 - y e) ≤ (∑ a ∈ star g j.val.center, y a) - 2)
    (hnQ : ∀ j, j.val.center ≠ r → 3 ≤ j.val.edges.card → Q j = ∅)
    (I : Finset ↥(L.filter fun c => 2 ≤ c.edges.card))
    (hI : ∀ j ∈ I, (∑ a ∈ star g j.val.center, y a) = 4 ∧ Q j = ∅)
    {B : Finset E} (hB : B ⊆ A)
    (hrest : ∀ e ∈ B, y e = 1 ∨ ∃ j, e ∈ Q j) :
    (B.card : ℝ) + 2 * (I.card : ℝ) ≤
      2 * (∑ v, ((∑ e ∈ star g v, y e) - 2)) + 2 := by
  let J := ↥(L.filter fun c => 2 ≤ c.edges.card)
  let p (e : E) := max 0 (4 * y e - 3)
  let z (v : V) := 2 * ((∑ a ∈ star g v, y a) - 2)
  let S (j : J) := ∑ e ∈ B ∩ j.val.edges, p e
  let T (j : J) := ∑ e ∈ Q j, (1 - p e)
  let Z (j : J) := S j + T j + (if j ∈ I then 2 else 0)
  have hz (v : V) : 0 ≤ z v := by dsimp [z]; linarith [hdeg v]
  have hprice (e : E) : 0 ≤ p e ∧ p e ≤ 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (by linarith [(hy e).2])⟩
  have hs (j : J) : S j ≤ z j.val.center ∧ (j.val.edges.card = 2 → S j = 0) := by
    have hx := h.source_charge hd hy hdeg hb hp hq hA hr hB j.val (mem_filter.mp j.property).1
    exact ⟨hx.1,fun h2 => by simp [S,hx.2 h2]⟩
  have ht (j : J) : T j ≤ 1 ∧ T j ≤ z j.val.center := by
    by_cases hn : (Q j).Nonempty
    · have hcard := le_antisymm (hcQ j) (card_pos.mpr hn)
      obtain ⟨e,he⟩ := card_eq_one.mp hcard
      have hw := hvQ j e (by simp [he])
      have hu : 4 * y e - 3 ≤ p e := le_max_right _ _
      simp only [T,he,sum_singleton,z]
      constructor <;> linarith [(hprice e).1]
    simp [T,not_nonempty_iff_eq_empty.mp hn,hz]
  have hmain (j : J) : Z j ≤ z j.val.center + (if j.val.center = r then 1 else 0) := by
    have hnonneg := hz j.val.center
    have hsize := (mem_filter.mp j.property).2
    by_cases hj : j ∈ I
    · have hz4 : z j.val.center = 4 := by simp [z,(hI j hj).1]; norm_num
      have hs2 : S j ≤ 2 := by
        have hcard := (card_le_card (inter_subset_inter (hB.trans hA) (Subset.refl j.val.edges)))
        have hquota := (hq _ (mem_filter.mp j.property).1).2
        have hle := (card_le_card (h.incident _ (mem_filter.mp j.property).1).2).trans
          (hd j.val.center)
        have hdeg4 := hd j.val.center
        have htwo : (B ∩ j.val.edges).card ≤ 2 := by
          split at hquota
          · next hx => have := hx.2.2; omega
          omega
        apply (sum_le_sum (s := B ∩ j.val.edges) (fun e _ => (hprice e).2)).trans
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast htwo
      simp only [Z,T,(hI j hj).2,sum_empty,hz4,if_pos hj]
      split <;> linarith
    simp only [Z,if_neg hj,add_zero]
    by_cases hv : j.val.center = r
    · rw [if_pos hv]
      exact add_le_add (hs j).1 (ht j).1
    rw [if_neg hv,add_zero]
    by_cases heq : j.val.edges.card = 2
    · rw [(hs j).2 heq,zero_add]
      exact (ht j).2
    rw [show T j = 0 by simp [T,hnQ j hv (by omega)],add_zero]
    exact (hs j).1
  have hroot (j : J) (hj : j.val.center = r) (h2 : j.val.edges.card = 2) :
      Z j ≤ z r / 2 + 1 := by
    rw [← hj]
    simp only [Z,(hs j).2 h2,zero_add]
    by_cases hi : j ∈ I
    · simp only [if_pos hi,T,(hI j hi).2,sum_empty,z,(hI j hi).1]
      norm_num
    rw [if_neg hi]
    linarith [(ht j).1,hz j.val.center]
  have hres := h.sum_center_charge hd Z z hz hmain hroot
  have hsp := h.charge_split hq B (hB.trans hA) Q p hprice fun e he =>
    (hrest e he).imp_left fun hu => by norm_num [p,hu]
  have hwt : (∑ j : J, if j ∈ I then (2 : ℝ) else 0) = 2 * I.card := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  unfold Z at hres
  rw [sum_add_distrib,hwt] at hres
  rw [mul_sum]
  exact (add_le_add_right hsp _).trans hres

#print axioms SearchGroups.cover_charge

end
end RailBridge.Paired
