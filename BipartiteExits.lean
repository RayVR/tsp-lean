import EvenComponents
import TwinOrientation

/-!
# Exit edge pairs

Each vertex in `I` has four edges in its cut.
Each subset `J` of `I` that is not empty has a vertex with a maximum of two cut edges in `inside g J`.
This module divides the cut at each vertex of `I` into two pairs of two edges.
For each subset `J` of `I` that is not empty, one vertex in `J` has its `false` pair in `border g J`.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq E] in
private lemma mem_border_of_sdiff_inside {I J : Finset V} {v : V} {e : E}
    (hJI : J ⊆ I) (hvJ : v ∈ J) (hev : e ∈ border g {v}) (heI : e ∉ inside g I) :
    e ∈ border g J := by
  rw [mem_border] at hev ⊢
  rw [mem_inside] at heI
  simp only [mem_singleton] at hev
  intro hiff
  by_cases h1 : (g e).1 = v
  · have h1J : (g e).1 ∈ J := h1 ▸ hvJ
    exact heI ⟨hJI h1J, hJI (hiff.mp h1J)⟩
  · have h2 : (g e).2 = v := by_contra fun h2 => hev (iff_of_false h1 h2)
    have h2J : (g e).2 ∈ J := h2 ▸ hvJ
    exact heI ⟨hJI (hiff.mpr h2J), hJI h2J⟩

omit [Fintype V] in
/-- Divide each vertex cut in `I` into two pairs.
For each subset `J` of `I` that is not empty, one vertex in `J` has its `false` pair in `border g J`. -/
theorem pairs_out (I : Finset V)
    (h4 : ∀ v ∈ I, (border g {v}).card = 4)
    (hd : ∀ J : Finset V, J.Nonempty → J ⊆ I →
      ∃ v ∈ J, (inside g J ∩ border g {v}).card ≤ 2) :
    ∃ P : V → Bool → Finset E,
      (∀ v ∈ I, (∀ b, (P v b).card = 2) ∧
        Disjoint (P v false) (P v true) ∧ P v false ∪ P v true = border g {v}) ∧
      (∀ J : Finset V, J.Nonempty → J ⊆ I →
        ∃ v ∈ J, P v false ⊆ border g J) := by
  induction I using Finset.strongInduction with
  | H I ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨v, hvI, hvdeg⟩ := hd I hI Subset.rfl
      have hcard : 2 ≤ (border g {v} \ inside g I).card := by
        have hsum := card_sdiff_add_card_inter (border g {v}) (inside g I)
        rw [inter_comm] at hsum
        have h4v := h4 v hvI
        omega
      obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hcard
      have hAb : A ⊆ border g {v} := hAsub.trans sdiff_subset
      obtain ⟨P', hP'part, hP'out⟩ := ih (I.erase v) (erase_ssubset hvI)
        (fun u hu => h4 u (mem_of_mem_erase hu))
        (fun J hJ hJI => hd J hJ (hJI.trans (erase_subset v I)))
      refine ⟨fun u b => if u = v then (if b then border g {v} \ A else A) else P' u b, ?_, ?_⟩
      · intro u huI
        by_cases huv : u = v
        · subst huv
          refine ⟨fun b => ?_, ?_, ?_⟩
          · cases b
            · simpa using hAcard
            · simp only [↓reduceIte]
              rw [card_sdiff hAb, h4 u huI, hAcard]
          · simpa using disjoint_sdiff_self_right
          · simpa using union_sdiff_of_subset hAb
        · simpa [huv] using hP'part u (mem_erase.mpr ⟨huv, huI⟩)
      · intro J hJ hJI
        by_cases hvJ : v ∈ J
        · refine ⟨v, hvJ, fun e he => ?_⟩
          simp only [↓reduceIte] at he
          obtain ⟨hev, heI⟩ := mem_sdiff.mp (hAsub he)
          exact mem_border_of_sdiff_inside hJI hvJ hev heI
        · obtain ⟨u, huJ, huout⟩ := hP'out J hJ (subset_erase.mpr ⟨hJI, hvJ⟩)
          have huv : u ≠ v := fun h => hvJ (h ▸ huJ)
          exact ⟨u, huJ, by simpa [huv] using huout⟩
    · refine ⟨fun _ _ => ∅, ?_, ?_⟩
      · intro v hv
        exact (hI ⟨v, hv⟩).elim
      · intro J ⟨v, hv⟩ hJI
        exact (hI ⟨v, hJI hv⟩).elim

#print axioms pairs_out

/-!
## Colors for pairs on a bipartite set

Each vertex in `I` has two disjoint pairs of edges in its cut.
No edge in `inside g I` connects two vertices with the same label `p`.
The pairs on each label form a matching on the edge set.
Two colors then separate the two edges of each pair.
-/

omit [Fintype V] [DecidableEq E] in
private lemma eq_of_mem_border_fiber {I : Finset V} {p : V → Bool}
    (hb : ∀ e ∈ inside g I, p (g e).1 ≠ p (g e).2)
    {u v : V} (hu : u ∈ I) (hv : v ∈ I) (hpuv : p u = p v)
    {e : E} (heu : e ∈ border g {u}) (hev : e ∈ border g {v}) :
    u = v := by
  by_contra hne
  simp only [mem_border, mem_singleton] at heu hev
  by_cases h1 : (g e).1 = u
  · have h1v : (g e).1 ≠ v := by rwa [h1]
    have h2v : (g e).2 = v := by_contra fun h => hev (iff_of_false h1v h)
    exact hb e (mem_inside.mpr ⟨h1.symm ▸ hu, h2v.symm ▸ hv⟩) (by rw [h1, h2v, hpuv])
  · have h2u : (g e).2 = u := by_contra fun h => heu (iff_of_false h1 h)
    have h2v : (g e).2 ≠ v := by rwa [h2u]
    have h1v : (g e).1 = v := by_contra fun h => hev (iff_of_false h h2v)
    exact hb e (mem_inside.mpr ⟨h1v.symm ▸ hv, h2u.symm ▸ hu⟩) (by rw [h1v, h2u, hpuv])

/-- Color each pair with two different colors. -/
theorem color_exit_pairs (I : Finset V) (P : V → Bool → Finset E)
    (p : V → Bool) (hb : ∀ e ∈ inside g I, p (g e).1 ≠ p (g e).2)
    (hp : ∀ v ∈ I, (∀ b, (P v b).card = 2) ∧
      Disjoint (P v false) (P v true) ∧ P v false ∪ P v true = border g {v}) :
    ∃ t : E → Bool, ∀ v ∈ I, ∀ b c : Bool,
      ∃ e ∈ P v b, t e = c := by
  have hpair : ∀ (v : {v : V // v ∈ I}) (b : Bool),
      ∃ ab : E × E, ab.1 ≠ ab.2 ∧ P v.1 b = {ab.1, ab.2} := by
    intro v b
    obtain ⟨x, y, hxy, heq⟩ := card_eq_two.mp ((hp v.1 v.2).1 b)
    exact ⟨(x, y), hxy, heq⟩
  choose pair hne heq using hpair
  let Idx (s : Bool) := {v : V // v ∈ I ∧ p v = s} × Bool
  let M (s : Bool) : Idx s → E × E := fun q => pair ⟨q.1.1, q.1.2.1⟩ q.2
  have hmem (s : Bool) (q : Idx s) (x : E) (hx : EvenComplements.Incident (M s) q x) :
      x ∈ P q.1.1 q.2 := by
    rw [heq ⟨q.1.1, q.1.2.1⟩ q.2]
    simpa [M, EvenComplements.Incident] using hx
  have hsub (v : V) (hv : v ∈ I) (b : Bool) : P v b ⊆ border g {v} := by
    rw [← (hp v hv).2.2]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have hone (s : Bool) (x : E) (q r : Idx s)
      (hq : EvenComplements.Incident (M s) q x) (hr : EvenComplements.Incident (M s) r x) :
      q = r := by
    have hxq : x ∈ P q.1.1 q.2 := hmem s q x hq
    have hxr : x ∈ P r.1.1 r.2 := hmem s r x hr
    have hv : q.1.1 = r.1.1 := eq_of_mem_border_fiber hb q.1.2.1 r.1.2.1
      (q.1.2.2.trans r.1.2.2.symm)
      (hsub q.1.1 q.1.2.1 q.2 hxq) (hsub r.1.1 r.1.2.1 r.2 hxr)
    have hxr' : x ∈ P q.1.1 r.2 := hv ▸ hxr
    have hdisj : Disjoint (P q.1.1 false) (P q.1.1 true) := (hp q.1.1 q.1.2.1).2.1
    have hbool : q.2 = r.2 := by
      cases hq2 : q.2 <;> cases hr2 : r.2
      · rfl
      · exact (disjoint_left.mp hdisj (hq2 ▸ hxq) (hr2 ▸ hxr')).elim
      · exact (disjoint_left.mp hdisj (hr2 ▸ hxr') (hq2 ▸ hxq)).elim
      · rfl
    exact Prod.ext (Subtype.ext hv) hbool
  obtain ⟨t, htFalse, htTrue⟩ := RailBridge.two_matchings_color (M false) (M true)
    (fun q => hne ⟨q.1.1, q.1.2.1⟩ q.2) (fun q => hne ⟨q.1.1, q.1.2.1⟩ q.2)
    (hone false) (hone true)
  refine ⟨t, fun v hv b c => ?_⟩
  have hdiff : t (pair ⟨v, hv⟩ b).1 ≠ t (pair ⟨v, hv⟩ b).2 := by
    cases hs : p v
    · exact htFalse (⟨v, hv, hs⟩, b)
    · exact htTrue (⟨v, hv, hs⟩, b)
  have heq' := heq ⟨v, hv⟩ b
  by_cases h1 : t (pair ⟨v, hv⟩ b).1 = c
  · exact ⟨(pair ⟨v, hv⟩ b).1, by simp [heq'], h1⟩
  · refine ⟨(pair ⟨v, hv⟩ b).2, by simp [heq'], ?_⟩
    cases h1' : t (pair ⟨v, hv⟩ b).1 <;> cases h2' : t (pair ⟨v, hv⟩ b).2 <;>
      cases c <;> simp_all

#print axioms color_exit_pairs

/-!
## Color load at paired ports

Each vertex in `Kᶜ` has two disjoint edge pairs in its cut.
Each pair has one edge of each color.
Each vertex in `Kᶜ` has two edges of color `c`.
This color also has an edge in the cut of each nonempty subset of `Kᶜ`.
-/

omit [Fintype E] [DecidableEq E] in
private lemma card_filter_eq_one_of_two {S : Finset E} {t : E → Bool}
    (h2 : S.card = 2) (hb : ∀ c : Bool, ∃ e ∈ S, t e = c) (c : Bool) :
    (S.filter fun e => t e = c).card = 1 := by
  obtain ⟨e₁, he₁, ht₁⟩ := hb c
  obtain ⟨e₂, he₂, ht₂⟩ := hb (!c)
  have h1 : 0 < (S.filter fun e => t e = c).card :=
    card_pos.mpr ⟨e₁, mem_filter.mpr ⟨he₁, ht₁⟩⟩
  have h2' : 0 < (S.filter fun e => ¬ t e = c).card :=
    card_pos.mpr ⟨e₂, mem_filter.mpr ⟨he₂, by simp [ht₂]⟩⟩
  have hsum := filter_card_add_filter_neg_card_eq_card (s := S) (p := fun e => t e = c)
  omega

omit [Fintype V] in
private lemma border_singleton_subset_compl_inside {K : Finset V} {v : V} (hv : v ∉ K) :
    border g {v} ⊆ (inside g K)ᶜ := by
  intro e he
  rw [mem_compl, mem_inside]
  rintro ⟨h1, h2⟩
  rw [mem_border, mem_singleton, mem_singleton] at he
  exact he ⟨fun h => (hv (h ▸ h1)).elim, fun h => (hv (h ▸ h2)).elim⟩

/-- Each color has degree two on `Kᶜ` and crosses the cut of each nonempty subset of `Kᶜ`. -/
theorem color_exit_load (K : Finset V) (P : V → Bool → Finset E)
    (hp : ∀ v ∈ Kᶜ, (∀ b, (P v b).card = 2) ∧
      Disjoint (P v false) (P v true) ∧ P v false ∪ P v true = border g {v})
    (hex : ∀ J : Finset V, J.Nonempty → J ⊆ Kᶜ →
      ∃ v ∈ J, P v false ⊆ border g J)
    (t : E → Bool)
    (ht : ∀ v ∈ Kᶜ, ∀ b c : Bool, ∃ e ∈ P v b, t e = c) (c : Bool) :
    let R := (inside g K)ᶜ.filter fun e => t e = c
    (∀ v ∉ K, (R ∩ border g {v}).card = 2) ∧
      (∀ J : Finset V, J.Nonempty → J ⊆ Kᶜ → (R ∩ border g J).Nonempty) := by
  intro R
  refine ⟨fun v hv => ?_, fun J hJ hJK => ?_⟩
  · have hvK : v ∈ Kᶜ := mem_compl.mpr hv
    obtain ⟨hcard, hdisj, hunion⟩ := hp v hvK
    have hsub : border g {v} ⊆ (inside g K)ᶜ := border_singleton_subset_compl_inside hv
    have heq : R ∩ border g {v} = (border g {v}).filter fun e => t e = c := by
      ext e
      simp only [R, mem_inter, mem_filter]
      exact ⟨fun ⟨⟨_, htc⟩, heb⟩ => ⟨heb, htc⟩, fun ⟨heb, htc⟩ => ⟨⟨hsub heb, htc⟩, heb⟩⟩
    rw [heq, ← hunion, filter_union,
      card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
      card_filter_eq_one_of_two (hcard false) (ht v hvK false) c,
      card_filter_eq_one_of_two (hcard true) (ht v hvK true) c]
  · obtain ⟨v, hvJ, hsubJ⟩ := hex J hJ hJK
    have hvK : v ∈ Kᶜ := hJK hvJ
    obtain ⟨e, heP, htc⟩ := ht v hvK false c
    have heB : e ∈ border g {v} := (hp v hvK).2.2 ▸ mem_union_left _ heP
    have heC : e ∈ (inside g K)ᶜ :=
      border_singleton_subset_compl_inside (mem_compl.mp hvK) heB
    exact ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨heC, htc⟩, hsubJ heP⟩⟩

#print axioms color_exit_load

/-!
## Connected edge sets from external cuts

A map that agrees on `inside g K` is constant on `K`.
If the map also agrees on `R`, the vertices with a different value are in `Kᶜ`.
If this set is not empty, an edge of `R` across this set gives a contradiction.
-/

/-- `R ∪ inside g K` connects all vertices.
The edge set `inside g K` connects `K`, and each subset of `Kᶜ` that is not empty has a cut edge in `R`. -/
theorem exits_connected (K : Finset V) (R : Finset E) (hne : K.Nonempty)
    (hK : ∀ f : V → Bool, (∀ e ∈ inside g K, f (g e).1 = f (g e).2) →
      ∀ v ∈ K, ∀ u ∈ K, f v = f u)
    (hR : ∀ J : Finset V, J.Nonempty → J ⊆ Kᶜ → (R ∩ border g J).Nonempty) :
    Connected g (R ∪ inside g K) := by
  intro f hf u v
  obtain ⟨r, hr⟩ := hne
  have hconst : ∀ w ∈ K, f w = f r :=
    fun w hw => hK f (fun e he => hf e (mem_union_right R he)) w hw r hr
  let J : Finset V := univ.filter fun x => f x ≠ f r
  have hJsub : J ⊆ Kᶜ := fun x hx =>
    mem_compl.mpr fun hxK => (mem_filter.mp hx).2 (hconst x hxK)
  have hJempty : ¬ J.Nonempty := fun hJne => by
    obtain ⟨e, he⟩ := hR J hJne hJsub
    obtain ⟨heR, heb⟩ := mem_inter.mp he
    have hfe : f (g e).1 = f (g e).2 := hf e (mem_union_left (inside g K) heR)
    exact (mem_border.mp heb) (by simp [J, hfe])
  have hall : ∀ x : V, f x = f r := fun x =>
    if h : f x = f r then h else (hJempty ⟨x, mem_filter.mpr ⟨mem_univ x, h⟩⟩).elim
  exact (hall u).trans (hall v).symm

#print axioms exits_connected


end
end RailBridge.Uniform
