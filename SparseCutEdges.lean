import SelectedCutTours

namespace SparseCutEdges
open TSPRealTours SelectedCutTours

variable {V : Type*}

section
variable [DecidableEq V]

/-- Tour entries with no edge in `C` in the two directions. -/
def cleanEntries (cut : V → Bool) (C : Finset (V × V)) (r : V) (l : List V) : Finset (V × V) :=
  (entries cut r l).filter (fun e => e ∉ C ∧ e.swap ∉ C)

/-- In an optimal tour, the number `t` of clean entries obeys `t * (t - 1) ≤ 2 * B.card`. -/
theorem clean_entries_sq_le (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (cut : V → Bool) (r : V) (l : List V) (ht : IsTour r l)
    (C B : Finset (V × V))
    (hg : ∀ a b x y, cut a = false → cut x = false → cut b = true → cut y = true →
      a ≠ x → b ≠ y →
      (a, b) ∉ C → (b, a) ∉ C → (x, y) ∉ C → (y, x) ∉ C →
      (a, x) ∉ B → (x, a) ∉ B → (b, y) ∉ B → (y, b) ∉ B →
      c a x + c b y < c a b + c x y)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    (cleanEntries cut C r l).card * ((cleanEntries cut C r l).card - 1) ≤ 2 * B.card := by
  let E := cleanEntries cut C r l
  let S := B ∪ B.image Prod.swap
  have hS : S.card ≤ 2 * B.card := by
    calc
      S.card ≤ B.card + (B.image Prod.swap).card := Finset.card_union_le _ _
      _ ≤ B.card + B.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * B.card := (two_mul _).symm
  have hpair : ∀ p ∈ E.offDiag, (p.1.1, p.2.1) ∈ S ∨ (p.1.2, p.2.2) ∈ S := by
    intro p hp
    by_contra h
    push_neg at h
    rcases p with ⟨⟨a, b⟩, ⟨x, y⟩⟩
    simp only [Finset.mem_offDiag, E, cleanEntries, Finset.mem_filter, Prod.swap_prod_mk] at hp
    obtain ⟨⟨he, habC, hbaC⟩, ⟨hf, hxyC, hyxC⟩, hne⟩ := hp
    obtain ⟨hax, hby, hay, hbx⟩ := entries_disjoint ht he hf hne
    obtain ⟨heArc, ha, hb⟩ := mem_entries.mp he
    obtain ⟨hfArc, hx, hy⟩ := mem_entries.mp hf
    have haxB : (a, x) ∉ B := fun hm => h.1 (Finset.mem_union_left _ hm)
    have hxaB : (x, a) ∉ B := fun hm =>
      h.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.swap hm))
    have hbyB : (b, y) ∉ B := fun hm => h.2 (Finset.mem_union_left _ hm)
    have hybB : (y, b) ∉ B := fun hm =>
      h.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.swap hm))
    obtain ⟨l', ht', hlt⟩ := improve_pair c hs ht heArc hfArc hax hbx hay
      (hg a b x y ha hx hb hy hax hby habC hbaC hxyC hyxC haxB hxaB hbyB hybB)
    exact (not_lt_of_ge (ho l' ht')) hlt
  have hinj : E.offDiag.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn
      (fun p => if (p.1.1, p.2.1) ∈ S then (p.1.1, p.2.1) else (p.1.2, p.2.2))
    · intro p hp
      simp only [Finset.mem_coe] at hp ⊢
      split_ifs with h1
      · exact h1
      · exact (hpair p hp).resolve_left h1
    · intro p hp q hq heq
      simp only [Finset.mem_coe, Finset.mem_offDiag, E, cleanEntries, Finset.mem_filter] at hp hq
      have hp1 := hp.1.1
      have hp2 := hp.2.1.1
      have hq1 := hq.1.1
      have hq2 := hq.2.1.1
      have hfst {e f : V × V} (he : e ∈ entries cut r l) (hf : f ∈ entries cut r l)
          (h : e.1 = f.1) : e = f := by
        by_contra hne
        exact (entries_disjoint ht he hf hne).1 h
      have hsnd {e f : V × V} (he : e ∈ entries cut r l) (hf : f ∈ entries cut r l)
          (h : e.2 = f.2) : e = f := by
        by_contra hne
        exact (entries_disjoint ht he hf hne).2.1 h
      dsimp only at heq
      split_ifs at heq with h1 h2 h2
      · rcases Prod.mk.inj heq with ⟨h11, h21⟩
        exact Prod.ext (hfst hp1 hq1 h11) (hfst hp2 hq2 h21)
      · have h12 := (Prod.mk.inj heq).1
        have hp1f := (mem_entries.mp hp1).2.1
        have hq1t := (mem_entries.mp hq1).2.2
        rw [h12, hq1t] at hp1f
        cases hp1f
      · have h12 := (Prod.mk.inj heq).1
        have hp1t := (mem_entries.mp hp1).2.2
        have hq1f := (mem_entries.mp hq1).2.1
        rw [h12, hq1f] at hp1t
        cases hp1t
      · rcases Prod.mk.inj heq with ⟨h12, h22⟩
        exact Prod.ext (hsnd hp1 hq1 h12) (hsnd hp2 hq2 h22)
  have hcard : E.card * (E.card - 1) = E.offDiag.card := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  exact hcard.le.trans (hinj.trans hS)

/-- For `t` clean exits of an optimal tour, `t * (t - 1) ≤ 2 * B.card`. -/
theorem clean_exits_sq_le (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (cut : V → Bool) (r : V) (l : List V) (ht : IsTour r l)
    (C B : Finset (V × V))
    (hg : ∀ a b x y, cut a = false → cut x = false → cut b = true → cut y = true →
      a ≠ x → b ≠ y →
      (a, b) ∉ C → (b, a) ∉ C → (x, y) ∉ C → (y, x) ∉ C →
      (a, x) ∉ B → (x, a) ∉ B → (b, y) ∉ B → (y, b) ∉ B →
      c a x + c b y < c a b + c x y)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    (cleanEntries cutᶜ C r l).card * ((cleanEntries cutᶜ C r l).card - 1) ≤ 2 * B.card := by
  refine clean_entries_sq_le c hs cutᶜ r l ht C B ?_ ho
  intro a b x y ha hx hb hy hax hby habC hbaC hxyC hyxC haxB hxaB hbyB hybB
  simp only [Pi.compl_apply, Bool.compl_eq_bnot, Bool.not_eq_false', Bool.not_eq_true']
    at ha hx hb hy
  rw [add_comm (c a x), hs a b, hs x y]
  exact hg b a y x hb hy ha hx hby hax hbaC habC hyxC hxyC hbyB hybB haxB hxaB

end

/-- A tour on a minimum of three vertices contains no antiparallel pair of arcs. -/
theorem no_antiparallel {r a b : V} {l : List V} (ht : IsTour r l)
    (h3 : 3 ≤ (r :: l).length)
    (hab : (a, b) ∈ arcs r l r) (hba : (b, a) ∈ arcs r l r) : False := by
  have start (t : List V) (hnd : ((arcs a t a).map Prod.fst).Nodup)
      (hnot : a ∉ t) (htlen : 2 ≤ t.length)
      (h₁ : (a, b) ∈ arcs a t a) (h₂ : (b, a) ∈ arcs a t a) : False := by
    rcases t with _ | ⟨v, _ | ⟨w, u⟩⟩
    · simp at htlen
    · simp at htlen
    · have hv : (a, b) = (a, v) := List.inj_on_of_nodup_map hnd h₁ (by simp) rfl
      cases hv
      have hw : (b, a) = (b, w) := List.inj_on_of_nodup_map hnd h₂ (by simp) rfl
      cases hw
      exact hnot (by simp)
  have hlen : 2 ≤ l.length := by simpa using h3
  by_cases hra : a = r
  · subst r
    exact start l (arcs_nodup ht).1 ht.2.1 hlen hab hba
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem ((ht.2.2 a).resolve_left hra)
    have perm : (arcs r (p ++ a :: q) r).Perm (arcs a (q ++ r :: p) a) := by
      rw [arcs_split, arcs_split a]
      exact List.perm_append_comm
    have hnd := (perm.map Prod.fst).nodup_iff.mp (arcs_nodup ht).1
    have hpaq := List.nodup_append.mp ht.1
    have haq : a ∉ q := (List.nodup_cons.mp hpaq.2.1).1
    have hap : a ∉ p := fun hm => hpaq.2.2 hm (by simp)
    have hnot : a ∉ q ++ r :: p := by
      simp [haq, hap, hra]
    have hrotlen : 2 ≤ (q ++ r :: p).length := by
      simp at hlen ⊢
      omega
    exact start (q ++ r :: p) hnd hnot hrotlen (perm.mem_iff.mp hab) (perm.mem_iff.mp hba)

/-- A tour on a minimum of three vertices uses each undirected edge in `C` a maximum of one time. -/
private theorem exceptional_crossings_le [DecidableEq V] (cut : V → Bool)
    (C : Finset (V × V)) {r : V} {l : List V} (ht : IsTour r l)
    (h3 : 3 ≤ (r :: l).length) :
    ((entries cut r l).filter (fun e => e ∈ C ∨ e.swap ∈ C)).card +
    ((entries cutᶜ r l).filter (fun e => e ∈ C ∨ e.swap ∈ C)).card ≤ C.card := by
  let A₁ := (entries cut r l).filter (fun e => e ∈ C ∨ e.swap ∈ C)
  let A₂ := (entries cutᶜ r l).filter (fun e => e ∈ C ∨ e.swap ∈ C)
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (mem_entries.mp (Finset.mem_filter.mp he1).1).2.1
    have h2 := (mem_entries.mp (Finset.mem_filter.mp he2).1).2.1
    simp [h1] at h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hmem_arc : ∀ e ∈ A₁ ∪ A₂, e ∈ arcs r l r := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact (mem_entries.mp (Finset.mem_filter.mp h).1).1
    · exact (mem_entries.mp (Finset.mem_filter.mp h).1).1
  have hmem_C : ∀ e ∈ A₁ ∪ A₂, e ∈ C ∨ e.swap ∈ C := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp h).2
  apply Finset.card_le_card_of_injOn (fun e => if e ∈ C then e else e.swap)
  · intro e he
    simp only [Finset.mem_coe] at he ⊢
    split_ifs with hC
    · exact hC
    · exact (hmem_C e he).resolve_left hC
  · intro e he f hf heq
    simp only [Finset.mem_coe] at he hf
    dsimp only at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · rcases e with ⟨a, b⟩
      have hba : (b, a) ∈ arcs r l r := by
        have : f = (b, a) := by simpa using congrArg Prod.swap heq.symm
        simpa [this] using hmem_arc f hf
      exact (no_antiparallel ht h3 (hmem_arc (a, b) he) hba).elim
    · rcases f with ⟨a, b⟩
      have hba : (b, a) ∈ arcs r l r := by
        have : e = (b, a) := by simpa using congrArg Prod.swap heq
        simpa [this] using hmem_arc e he
      exact (no_antiparallel ht h3 (hmem_arc (a, b) hf) hba).elim
    · exact Prod.swap_injective heq

/-- Cut bound for an optimal tour on three or more vertices.
Each undirected edge in `C` adds at most one crossing.
The quadratic bound from `B` applies to the clean crossings. -/
theorem crossing_bound_sparse (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (cut : V → Bool) (r : V) (l : List V) (ht : IsTour r l)
    (h3 : 3 ≤ (r :: l).length)
    (C B : Finset (V × V)) (s : ℕ) (hsB : 2 * B.card < (s + 1) * s)
    (hg : ∀ a b x y, cut a = false → cut x = false → cut b = true → cut y = true →
      a ≠ x → b ≠ y →
      (a, b) ∉ C → (b, a) ∉ C → (x, y) ∉ C → (y, x) ∉ C →
      (a, x) ∉ B → (x, a) ∉ B → (b, y) ∉ B → (y, b) ∉ B →
      c a x + c b y < c a b + c x y)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    crossing cut r l r ≤ C.card + 2 * s := by
  classical
  have hle_of_sq {t : ℕ} (hsq : t * (t - 1) ≤ 2 * B.card) : t ≤ s := by
    by_contra hlt
    have hs1 : s + 1 ≤ t := Nat.lt_of_not_ge hlt
    have hs0 : s ≤ t - 1 := Nat.le_sub_one_of_lt hs1
    have hmul : (s + 1) * s ≤ t * (t - 1) := Nat.mul_le_mul hs1 hs0
    omega
  have hclean₁ : (cleanEntries cut C r l).card ≤ s :=
    hle_of_sq (clean_entries_sq_le c hs cut r l ht C B hg ho)
  have hclean₂ : (cleanEntries cutᶜ C r l).card ≤ s :=
    hle_of_sq (clean_exits_sq_le c hs cut r l ht C B hg ho)
  have hsplit (p : V → Bool) :
      (entries p r l).card =
        (cleanEntries p C r l).card +
        ((entries p r l).filter (fun e => e ∈ C ∨ e.swap ∈ C)).card := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card
      (s := entries p r l) (p := fun e => e ∈ C ∨ e.swap ∈ C)
    have hneg : (entries p r l).filter (fun e => ¬(e ∈ C ∨ e.swap ∈ C)) =
        cleanEntries p C r l := by
      ext e
      simp [cleanEntries]
    rw [hneg, Nat.add_comm] at h
    exact h.symm
  have hexc := exceptional_crossings_le cut C ht h3
  have hcross : crossing cut r l r = (entries cut r l).card + (entries cutᶜ r l).card := by
    have h1 := closed_crossing cut r l
    have h2 := closed_crossing cutᶜ r l
    have h3' := crossing_compl cut r r l
    rw [card_entries cut ht, card_entries cutᶜ ht]
    omega
  rw [hcross, hsplit cut, hsplit cutᶜ]
  omega

#print axioms clean_entries_sq_le
#print axioms clean_exits_sq_le
#print axioms no_antiparallel
#print axioms crossing_bound_sparse

end SparseCutEdges
