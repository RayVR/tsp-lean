import PortSigns
import TwinOrientation

/-!
# Edge colors for pairs with binary labels

Each vertex in `I` has two disjoint pairs of edges in its cut.
A label `p v b` identifies each pair at `v ∈ I`.
If an edge is in pairs at two different vertices in `I`, these pairs have opposite labels.
The pairs with each label are a matching on the edge set.
Two colors then give one edge of each color in each pair.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Binary labels on the pairs are sufficient.
If an edge is in pairs at two different vertices, these pairs have opposite labels. -/
theorem labeled_exit_pairs (I : Finset V) (P : V → Bool → Finset E)
    (p : V → Bool → Bool)
    (hb : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ∀ b c : Bool, ∀ e ∈ P u b, e ∈ P v c → p u b ≠ p v c)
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
  let Idx (s : Bool) := {q : V × Bool // q.1 ∈ I ∧ p q.1 q.2 = s}
  let M (s : Bool) : Idx s → E × E := fun q => pair ⟨q.1.1, q.2.1⟩ q.1.2
  have hmem (s : Bool) (q : Idx s) (x : E) (hx : EvenComplements.Incident (M s) q x) :
      x ∈ P q.1.1 q.1.2 := by
    rw [heq ⟨q.1.1, q.2.1⟩ q.1.2]
    simpa [M, EvenComplements.Incident] using hx
  have hone (s : Bool) (x : E) (q r : Idx s)
      (hq : EvenComplements.Incident (M s) q x) (hr : EvenComplements.Incident (M s) r x) :
      q = r := by
    have hxq : x ∈ P q.1.1 q.1.2 := hmem s q x hq
    have hxr : x ∈ P r.1.1 r.1.2 := hmem s r x hr
    have hv : q.1.1 = r.1.1 := by
      by_contra hne_v
      exact hb q.1.1 q.2.1 r.1.1 r.2.1 hne_v q.1.2 r.1.2 x hxq hxr
        (q.2.2.trans r.2.2.symm)
    have hxr' : x ∈ P q.1.1 r.1.2 := hv ▸ hxr
    have hdisj : Disjoint (P q.1.1 false) (P q.1.1 true) := (hp q.1.1 q.2.1).2.1
    have hbool : q.1.2 = r.1.2 := by
      cases hq2 : q.1.2 <;> cases hr2 : r.1.2
      · rfl
      · exact (disjoint_left.mp hdisj (hq2 ▸ hxq) (hr2 ▸ hxr')).elim
      · exact (disjoint_left.mp hdisj (hr2 ▸ hxr') (hq2 ▸ hxq)).elim
      · rfl
    exact Subtype.ext (Prod.ext hv hbool)
  obtain ⟨t, htFalse, htTrue⟩ := RailBridge.two_matchings_color (M false) (M true)
    (fun q => hne ⟨q.1.1, q.2.1⟩ q.1.2) (fun q => hne ⟨q.1.1, q.2.1⟩ q.1.2)
    (hone false) (hone true)
  refine ⟨t, fun v hv b c => ?_⟩
  have hdiff : t (pair ⟨v, hv⟩ b).1 ≠ t (pair ⟨v, hv⟩ b).2 := by
    cases hs : p v b
    · exact htFalse ⟨(v, b), hv, hs⟩
    · exact htTrue ⟨(v, b), hv, hs⟩
  have heq' := heq ⟨v, hv⟩ b
  by_cases h1 : t (pair ⟨v, hv⟩ b).1 = c
  · exact ⟨(pair ⟨v, hv⟩ b).1, by simp [heq'], h1⟩
  · refine ⟨(pair ⟨v, hv⟩ b).2, by simp [heq'], ?_⟩
    cases h1' : t (pair ⟨v, hv⟩ b).1 <;> cases h2' : t (pair ⟨v, hv⟩ b).2 <;>
      cases c <;> simp_all

#print axioms labeled_exit_pairs

/-- Signs on edges to predecessors give two pairs at each vertex.
Each pair has opposite edge colors. The first pair gives exits. -/
theorem signed_exit_pairs (I : Finset V) (h4 : ∀ v ∈ I, (border g {v}).card = 4)
    (D : V → Finset E)
    (hd : ∀ v ∈ I, D v ⊆ inside g I ∩ border g {v} ∧ (D v).card ≤ 2)
    (ho : ∀ e ∈ inside g I, (g e).1 ≠ (g e).2 →
      (e ∈ D (g e).1 ↔ e ∉ D (g e).2))
    (hx : ∀ J : Finset V, J.Nonempty → J ⊆ I →
      ∃ v ∈ J, inside g J ∩ border g {v} ⊆ D v)
    (z : V → Bool)
    (hz : ∀ v ∈ I, border g {v} ⊆ inside g I →
      Even ((border g {v}).filter fun e => portSign g D z v e = true).card) :
    ∃ P : V → Bool → Finset E, ∃ t : E → Bool,
      (∀ v ∈ I, (∀ b, (P v b).card = 2) ∧
        Disjoint (P v false) (P v true) ∧ P v false ∪ P v true = border g {v}) ∧
      (∀ J : Finset V, J.Nonempty → J ⊆ I → ∃ v ∈ J, P v false ⊆ border g J) ∧
      ∀ v ∈ I, ∀ b c : Bool, ∃ e ∈ P v b, t e = c := by
  have hav (v : V) (hv : v ∈ I) := paired_bits (border g {v}) _ (D v)
    (portSign g D z v) (h4 v hv) inter_subset_right (hd v hv).1 (hd v hv).2
    (fun e he f hf => by simp [portSign, he, hf])
    (fun h => hz v hv (inter_eq_right.mp h))
  choose! P q hp hpq hcov hne hbit using hav
  have hpair (v : V) (hv : v ∈ I) := And.intro (hp v hv) (And.intro (hpq v hv) (hcov v hv))
  have hsub (v : V) (hv : v ∈ I) (b : Bool) : P v b ⊆ border g {v} := by
    rw [← hcov v hv]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  obtain ⟨t, ht⟩ := labeled_exit_pairs I P q (fun u hu v hv huv b c e he hf => by
    have he' := hsub u hu b he
    have hf' := hsub v hv c hf
    obtain ⟨hI, hdiff⟩ := portSign_opposite ho z hu hv huv he' hf'
    rw [hbit u hu b e he (mem_inter.mpr ⟨hI, he'⟩), hbit v hv c e hf (mem_inter.mpr ⟨hI, hf'⟩)]
    exact hdiff) hpair
  refine ⟨P, t, hpair, ?_, ht⟩
  intro J hn hJ
  obtain ⟨v, hv, hs⟩ := hx J hn hJ
  refine ⟨v, hv, fun e he => ?_⟩
  have h := hsub v (hJ hv) false he
  have hnJ : e ∉ inside g J :=
    fun hi => disjoint_left.mp (hne v (hJ hv)) he (hs (mem_inter.mpr ⟨hi, h⟩))
  rw [mem_inside] at hnJ
  simp only [mem_border, mem_singleton] at h ⊢
  exact fun hi => h ⟨fun he => by subst v; exact (hnJ ⟨hv, hi.mp hv⟩).elim,
    fun he => by subst v; exact (hnJ ⟨hi.mpr hv, hv⟩).elim⟩

#print axioms signed_exit_pairs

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
