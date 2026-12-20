import EvenComponents

/-!
# Internal edge selections

Each subset `J` of `I` that is not empty has a vertex with a maximum of two cut edges in `inside g J`.
Select at most two edges to predecessors at each vertex of `I`.
Each edge in `inside g I` with two different endpoints is in the selection of one endpoint.
For each subset `J` of `I` that is not empty, one vertex in `J` has all its internal cut edges in its selection.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq E] in
private lemma inside_subset_of_subset {A B : Finset V} (hAB : A ⊆ B) :
    inside g A ⊆ inside g B := by
  intro e he
  obtain ⟨h1, h2⟩ := mem_inside.mp he
  exact mem_inside.mpr ⟨hAB h1, hAB h2⟩

omit [Fintype V] in
/-- Select edges to predecessors. One vertex in each nonempty set has all its internal edges in this selection. -/
theorem earlier_ports (I : Finset V)
    (hd : ∀ J : Finset V, J.Nonempty → J ⊆ I →
      ∃ v ∈ J, (inside g J ∩ border g {v}).card ≤ 2) :
    ∃ D : V → Finset E,
      (∀ v ∈ I, D v ⊆ inside g I ∩ border g {v} ∧ (D v).card ≤ 2) ∧
      (∀ e ∈ inside g I, (g e).1 ≠ (g e).2 →
        (e ∈ D (g e).1 ↔ e ∉ D (g e).2)) ∧
      (∀ J : Finset V, J.Nonempty → J ⊆ I →
        ∃ v ∈ J, inside g J ∩ border g {v} ⊆ D v) := by
  induction I using Finset.strongInduction with
  | H I ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨v, hvI, hvdeg⟩ := hd I hI Subset.rfl
      obtain ⟨D', hD'sub, hD'or, hD'cov⟩ := ih (I.erase v) (erase_ssubset hvI)
        (fun J hJ hJI => hd J hJ (hJI.trans (erase_subset v I)))
      refine ⟨fun u => if u = v then inside g I ∩ border g {v} else D' u, ?_, ?_, ?_⟩
      · intro u huI
        by_cases huv : u = v
        · subst huv
          simpa using hvdeg
        · obtain ⟨hsub, hcard⟩ := hD'sub u (mem_erase.mpr ⟨huv, huI⟩)
          refine ⟨?_, by simpa [huv] using hcard⟩
          simpa [huv] using hsub.trans
            (inter_subset_inter_right (inside_subset_of_subset (erase_subset v I)))
      · intro e heI hne
        obtain ⟨h1I, h2I⟩ := mem_inside.mp heI
        by_cases h1v : (g e).1 = v
        · have h2v : (g e).2 ≠ v := fun h => hne (h1v.trans h.symm)
          have he1 : e ∈ inside g I ∩ border g {v} :=
            mem_inter.mpr ⟨heI, mem_border.mpr (by simp [h1v, h2v])⟩
          have he2 : e ∉ D' (g e).2 := fun heD => by
            have hmem := (hD'sub (g e).2 (mem_erase.mpr ⟨h2v, h2I⟩)).1 heD
            exact (mem_erase.mp (mem_inside.mp (mem_inter.mp hmem).1).1).1 h1v
          simp [h1v, h2v, he1, he2]
        · by_cases h2v : (g e).2 = v
          · have he2 : e ∈ inside g I ∩ border g {v} :=
              mem_inter.mpr ⟨heI, mem_border.mpr (by simp [h1v, h2v])⟩
            have he1 : e ∉ D' (g e).1 := fun heD => by
              have hmem := (hD'sub (g e).1 (mem_erase.mpr ⟨h1v, h1I⟩)).1 heD
              exact (mem_erase.mp (mem_inside.mp (mem_inter.mp hmem).1).2).1 h2v
            simp [h1v, h2v, he1, he2]
          · have he' : e ∈ inside g (I.erase v) :=
              mem_inside.mpr ⟨mem_erase.mpr ⟨h1v, h1I⟩, mem_erase.mpr ⟨h2v, h2I⟩⟩
            simpa [h1v, h2v] using hD'or e he' hne
      · intro J hJ hJI
        by_cases hvJ : v ∈ J
        · refine ⟨v, hvJ, ?_⟩
          simpa using inter_subset_inter_right (inside_subset_of_subset hJI)
        · obtain ⟨u, huJ, hucov⟩ := hD'cov J hJ (subset_erase.mpr ⟨hJI, hvJ⟩)
          have huv : u ≠ v := fun h => hvJ (h ▸ huJ)
          exact ⟨u, huJ, by simpa [huv] using hucov⟩
    · refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
      · intro v hv
        exact (hI ⟨v, hv⟩).elim
      · intro e he
        exact (hI ⟨(g e).1, (mem_inside.mp he).1⟩).elim
      · intro J ⟨v, hv⟩ hJI
        exact (hI ⟨v, hJI hv⟩).elim

#print axioms earlier_ports

/-- Use the bit of the successor and its opposite on the two ends. -/
def portSign (g : E → V × V) (D : V → Finset E) (z : V → Bool) (v : V) (e : E) : Bool :=
  if e ∈ D v then z v else !z (if (g e).1 = v then (g e).2 else (g e).1)

omit [Fintype V] in
/-- The two ends of an internal edge have opposite signs. -/
theorem portSign_opposite {I : Finset V} {D : V → Finset E}
    (ho : ∀ e ∈ inside g I, (g e).1 ≠ (g e).2 →
      (e ∈ D (g e).1 ↔ e ∉ D (g e).2)) (z : V → Bool)
    {u v : V} (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v)
    {e : E} (he : e ∈ border g {u}) (hf : e ∈ border g {v}) :
    e ∈ inside g I ∧ portSign g D z u e ≠ portSign g D z v e := by
  simp only [mem_border, mem_singleton] at he hf
  have hends : ((g e).1 = u ∧ (g e).2 = v) ∨ ((g e).1 = v ∧ (g e).2 = u) := by
    by_cases h1 : (g e).1 = u
    · have h1v : (g e).1 ≠ v := by rwa [h1]
      exact Or.inl ⟨h1, by_contra fun h2 => hf (iff_of_false h1v h2)⟩
    · have h2 : (g e).2 = u := by_contra fun h2 => he (iff_of_false h1 h2)
      have h2v : (g e).2 ≠ v := by rwa [h2]
      exact Or.inr ⟨by_contra fun h1v => hf (iff_of_false h1v h2v), h2⟩
  have heI : e ∈ inside g I := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_inside.mpr ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
    · exact mem_inside.mpr ⟨h1.symm ▸ hv, h2.symm ▸ hu⟩
  have hopp : e ∈ D u ↔ e ∉ D v := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [h1, h2] using ho e heI (by rw [h1, h2]; exact hne)
    · have h := ho e heI (by rw [h1, h2]; exact hne.symm)
      rw [h1, h2] at h
      exact ⟨fun hu' hv' => h.mp hv' hu', fun hnv => not_not.mp (mt h.mpr hnv)⟩
  have hother : (if (g e).1 = u then (g e).2 else (g e).1) = v ∧
      (if (g e).1 = v then (g e).2 else (g e).1) = u := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hne, hne.symm]
  refine ⟨heI, ?_⟩
  unfold portSign
  rw [hother.1, hother.2]
  by_cases hdu : e ∈ D u
  · simp [hdu, hopp.mp hdu]
  · have hdv : e ∈ D v := not_not.mp (mt hopp.mpr hdu)
    simp [hdu, hdv]

#print axioms portSign_opposite

omit [Fintype V] in
/-- Only edges at vertices without an external neighbor need opposite endpoint labels. -/
theorem portSign_local {I : Finset V} (p : V → Bool)
    (hb : ∀ v ∈ I, border g {v} ⊆ inside g I →
      ∀ e ∈ border g {v}, p (g e).1 ≠ p (g e).2)
    (h4 : ∀ v ∈ I, (border g {v}).card = 4) (D : V → Finset E)
    (v : V) (hv : v ∈ I) (hfull : border g {v} ⊆ inside g I) :
    Even ((border g {v}).filter fun e => portSign g D p v e = true).card := by
  have hsign (e : E) (he : e ∈ border g {v}) : portSign g D p v e = p v := by
    have hops := hb v hv hfull e he
    simp only [mem_border, mem_singleton] at he
    unfold portSign
    split
    · rfl
    · by_cases h1 : (g e).1 = v
      · rw [if_pos h1]
        rw [h1] at hops
        exact (show ∀ a b : Bool, a ≠ b → (!b) = a by decide) _ _ hops
      · have h2 : (g e).2 = v := by_contra fun h => he (iff_of_false h1 h)
        rw [if_neg h1]
        rw [h2] at hops
        exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ hops
  have hs : ((border g {v}).filter fun e => portSign g D p v e = true) =
      ((border g {v}).filter fun _ => p v = true) :=
    filter_congr fun e he => by rw [hsign e he]
  rw [hs]
  cases p v <;> simp [h4 v hv, Nat.even_iff]

#print axioms portSign_local

/-!
## Even pairs on four ports

A set `W` of four edges has labels on a subset `J`.
If `J = W`, the number of `true` labels is even.
A subset `D` of `J` has a maximum of two edges, and all edges in `D` have the same label.
This module divides `W` into two pairs of two edges.
The first pair avoids `D`. Each pair has a single label on `J`.
-/

omit [Fintype E] in
private lemma extend_even_bits (W J : Finset E) (p : E → Bool) (hJ : J ⊆ W)
    (hp : J = W → Even (W.filter fun e => p e = true).card) :
    ∃ p' : E → Bool, (∀ e ∈ J, p' e = p e) ∧
      Even (W.filter fun e => p' e = true).card := by
  by_cases hev : Even (W.filter fun e => p e = true).card
  · exact ⟨p, fun _ _ => rfl, hev⟩
  · have hne : J ≠ W := fun h => hev (hp h)
    obtain ⟨x, hx⟩ := sdiff_nonempty.mpr fun h => hne (Subset.antisymm hJ h)
    obtain ⟨hxW, hxJ⟩ := mem_sdiff.mp hx
    let p' : E → Bool := fun e => if e = x then !p x else p e
    refine ⟨p', fun e he => by simp [p', show e ≠ x from fun h => hxJ (h ▸ he)], ?_⟩
    have herase : (W.erase x).filter (fun e => p' e = true) =
        (W.erase x).filter (fun e => p e = true) :=
      filter_congr fun e he => by simp [p', (mem_erase.mp he).1]
    have hW_eq : insert x (W.erase x) = W := insert_erase hxW
    have hnot : x ∉ (W.erase x).filter (fun e => p e = true) := by simp
    rw [← hW_eq, filter_insert] at hev
    rw [← hW_eq, filter_insert, herase]
    cases hpx : p x <;> simp [p', hpx, hnot, Nat.even_iff] at hev ⊢ <;> omega

omit [Fintype E] in
/-- Supply the missing labels on four edges. Keep the specified subset out of the first pair. -/
theorem paired_bits (W J D : Finset E) (p : E → Bool)
    (hW : W.card = 4) (hJ : J ⊆ W) (hD : D ⊆ J) (hd : D.card ≤ 2)
    (he : ∀ e ∈ D, ∀ f ∈ D, p e = p f)
    (hp : J = W → Even (W.filter fun e => p e = true).card) :
    ∃ P : Bool → Finset E, ∃ q : Bool → Bool,
      (∀ b, (P b).card = 2) ∧ Disjoint (P false) (P true) ∧ P false ∪ P true = W ∧
      Disjoint (P false) D ∧ (∀ b, ∀ e ∈ P b, e ∈ J → q b = p e) := by
  obtain ⟨p', hpJ, hev⟩ := extend_even_bits W J p hJ hp
  let S : Bool → Finset E := fun c => W.filter fun e => p' e = c
  have hsum : (S true).card + (S false).card = 4 := by
    have hneg : S false = W.filter fun e => ¬ p' e = true :=
      filter_congr fun _ _ => by simp
    rw [hneg, filter_card_add_filter_neg_card_eq_card, hW]
  by_cases h2 : (S true).card = 2
  · have h2f : (S false).card = 2 := by omega
    obtain ⟨c, hcD⟩ : ∃ c : Bool, Disjoint (S c) D := by
      by_cases h0 : Disjoint (S false) D
      · exact ⟨false, h0⟩
      · obtain ⟨f, hfF, hfD⟩ := not_disjoint_iff.mp h0
        refine ⟨true, disjoint_left.mpr fun e heT heD => ?_⟩
        have heq := he e heD f hfD
        rw [← hpJ e (hD heD), ← hpJ f (hD hfD), (mem_filter.mp heT).2, (mem_filter.mp hfF).2] at heq
        exact Bool.noConfusion heq
    refine ⟨fun b => if b then S (!c) else S c, fun b => if b then !c else c,
      fun b => by cases b <;> cases c <;> simp [h2, h2f], ?_, ?_, by simpa using hcD, ?_⟩
    · exact disjoint_left.mpr fun e h1 h2' => by
        simp only [↓reduceIte, Bool.false_eq_true, S, mem_filter] at h1 h2'
        rw [h1.2] at h2'
        cases c <;> simp at h2'
    · ext e
      simp only [↓reduceIte, Bool.false_eq_true, S, mem_union, mem_filter]
      cases h : p' e <;> cases c <;> simp [h]
    · intro b e heP heJ
      rw [← hpJ e heJ]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, S, mem_filter] at heP ⊢ <;>
        exact heP.2.symm
  · obtain ⟨c, hc⟩ : ∃ c : Bool, ∀ e ∈ W, p' e = c := by
      rcases hev with ⟨k, hk⟩
      change (S true).card = k + k at hk
      rcases (by omega : (S true).card = 0 ∨ (S false).card = 0) with h0 | h0
      · exact ⟨false, fun e heW => by
          simpa using filter_eq_empty_iff.mp (card_eq_zero.mp h0) heW⟩
      · exact ⟨true, fun e heW => by
          simpa using filter_eq_empty_iff.mp (card_eq_zero.mp h0) heW⟩
    have hcard : 2 ≤ (W \ D).card := by rw [card_sdiff (hD.trans hJ)]; omega
    obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hcard
    have hAW : A ⊆ W := hAsub.trans sdiff_subset
    refine ⟨fun b => if b then W \ A else A, fun _ => c, ?_,
      by simpa using disjoint_sdiff_self_right, by simpa using union_sdiff_of_subset hAW,
      by simpa using sdiff_disjoint.mono_left hAsub, fun _ e _ heJ => by
        rw [← hpJ e heJ, hc e (hJ heJ)]⟩
    intro b
    cases b
    · exact hAcard
    · simp only [↓reduceIte]; rw [card_sdiff hAW, hW, hAcard]

#print axioms paired_bits

end
end RailBridge.Uniform
