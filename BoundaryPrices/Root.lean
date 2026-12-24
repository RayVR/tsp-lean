import BoundaryPrices.Choices

/-!
# The fourth port and the root
-/

namespace RailBridge.ShorePrice

open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V} {W A X : Finset E} {p : E}

omit [Fintype V] [DecidableEq E] in
private theorem mem_star {e : E} : e ∈ Paired.star g u ↔
    (g e).1 ≠ (g e).2 ∧ ((g e).1 = u ∨ (g e).2 = u) := by
  simp only [Paired.star, mem_filter, mem_univ, true_and]
  by_cases h1 : (g e).1 = u <;> by_cases h2 : (g e).2 = u <;> simp [h1, h2]
  exact Ne.symm h2

omit [DecidableEq E] in
private theorem exterior_port_mem {e : E} (he : e ∈ border g S) :
    port g Sᶜ e ∈ Sᶜ := by
  by_cases h1 : (g e).1 ∈ S
  · have h2 : (g e).2 ∉ S := by
      intro h2
      exact mem_border.mp he (iff_of_true h1 h2)
    simp [port, h1, h2]
  · simp [port, h1]

omit [Fintype E] [DecidableEq E] in
private theorem exterior_port_ne {e : E}
    (hs : (g e).1 ≠ u ∧ (g e).2 ≠ u) : port g Sᶜ e ≠ u := by
  by_cases h1 : (g e).1 ∈ S <;> simp [port, h1, hs.1, hs.2]

omit [DecidableEq E] in
private theorem exterior_port_endpoint {e : E} (he : e ∈ border g S) :
    (g e).1 = port g Sᶜ e ∨ (g e).2 = port g Sᶜ e := by
  by_cases h1 : (g e).1 ∈ S
  · have h2 : (g e).2 ∉ S := by
      intro h2
      exact mem_border.mp he (iff_of_true h1 h2)
    exact .inr (by simp [port, h1, h2])
  · exact .inl (by simp [port, h1])

omit [Fintype E] in
private theorem pair_trace_separates (h : Separated g u S W A p)
    (hp : p ∈ A) (ha : A.card = 4) {e d : E}
    (he : e ∈ A) (hd : d ∈ A) (hne : e ≠ d) :
    ∃ f, Flat g u Sᶜ W f ∧ f (port g Sᶜ e) ≠ f (port g Sᶜ d) := by
  have hcard : (A.erase p).card = 3 := by rw [card_erase_of_mem hp, ha]
  have hlt : ({e,d} : Finset E).card < (A.erase p).card := by simp [hne,hcard]
  obtain ⟨k,hk,hkd⟩ := exists_mem_not_mem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hkd
  have sep (a c) (ha' : a ∈ A) (hc' : c ∈ A) (hap : a ≠ p)
      (hak : a ≠ k) (hac : a ≠ c) (hck : c ≠ k) :
      ∃ f, Flat g u Sᶜ W f ∧ f (port g Sᶜ a) ≠ f (port g Sᶜ c) := by
    have hsub : {a,k} ⊆ A.erase p :=
      insert_subset (mem_erase.mpr ⟨hap,ha'⟩) (singleton_subset_iff.mpr hk)
    obtain ⟨_,_,f,hf,htrace⟩ := h _ hsub (by simp [hak])
    refine ⟨f,hf,fun heq => ?_⟩
    have htrue := (htrace a ha').mp (by simp)
    rw [heq] at htrue
    have := (htrace c hc').mpr htrue
    simp [hac.symm,hck] at this
  by_cases hep : e = p
  · obtain ⟨f,hf,hne'⟩ :=
      sep d e hd he (by rw [← hep]; exact hne.symm) (Ne.symm hkd.2) hne.symm (Ne.symm hkd.1)
    exact ⟨f,hf,hne'.symm⟩
  · exact sep e d he hd hep (Ne.symm hkd.1) hne (Ne.symm hkd.2)

/-- If all pair traces occur outside, each exterior end needs its own original edge to the root. -/
theorem Separated.root_edges (h : Separated g u S W A p)
    (hp : p ∈ A) (ha : A.card = 4) (hx : EvenState g X) (hw : X ⊆ W)
    (hA : X ∩ border g S = A)
    (hs : ∀ e ∈ A, (g e).1 ≠ u ∧ (g e).2 ≠ u) :
    4 ≤ (X ∩ star g u).card := by
  let U : Finset V := Sᶜ.erase u
  let C : E → Finset V := fun e => (clusters g X U).part (port g Sᶜ e)
  have hportU {e : E} (he : e ∈ A) : port g Sᶜ e ∈ U := by
    have heB : e ∈ border g S := by
      rw [← hA] at he
      exact (mem_inter.mp he).2
    exact mem_erase.mpr ⟨exterior_port_ne (hs e he), exterior_port_mem heB⟩
  have hCpart {e : E} (he : e ∈ A) : C e ∈ (clusters g X U).parts :=
    ((clusters g X U).part_mem).mpr (hportU he)
  have hportC {e : E} (he : e ∈ A) : port g Sᶜ e ∈ C e :=
    (clusters g X U).mem_part (hportU he)
  have hC_ne {e d : E} (he : e ∈ A) (hd : d ∈ A) (hne : e ≠ d) : C e ≠ C d := by
    intro hcd
    obtain ⟨f, hf, hsep⟩ := pair_trace_separates h hp ha he hd hne
    have hrel : (paths g X U).r (port g Sᶜ e) (port g Sᶜ d) := by
      have hmem : port g Sᶜ d ∈ (clusters g X U).part (port g Sᶜ e) := by
        change port g Sᶜ d ∈ C e
        rw [hcd]
        exact hportC hd
      exact (mem_part.mp hmem).2.2
    apply hsep
    apply hrel f
    intro q hq
    obtain ⟨hqX, hqU⟩ := mem_inter.mp hq
    obtain ⟨h1U, h2U⟩ := mem_inside.mp hqU
    exact hf q (hw hqX) (mem_erase.mp h1U).2 (mem_erase.mp h2U).2
      (mem_erase.mp h1U).1 (mem_erase.mp h2U).1
  have heX {e : E} (he : e ∈ A) : e ∈ X := by
    rw [← hA] at he
    exact (mem_inter.mp he).1
  have heCut {e : E} (he : e ∈ A) : e ∈ X ∩ border g (C e) := by
    refine mem_inter.mpr ⟨heX he, ?_⟩
    have heB : e ∈ border g S := by
      rw [← hA] at he
      exact (mem_inter.mp he).2
    rcases exterior_port_endpoint heB with h1 | h2
    · have hnot : (g e).2 ∉ C e := fun hmem => by
        have hsub := (clusters g X U).le (hCpart he) hmem
        have hS : (g e).2 ∈ S := by
          have hport : port g Sᶜ e ∉ S := mem_compl.mp (exterior_port_mem heB)
          rw [← h1] at hport
          simpa [hport] using mem_border.mp heB
        exact (mem_compl.mp (mem_erase.mp hsub).2) hS
      simp [mem_border, h1, hportC he, hnot]
    · have hnot : (g e).1 ∉ C e := fun hmem => by
        have hsub := (clusters g X U).le (hCpart he) hmem
        have hS : (g e).1 ∈ S := by
          have hport : port g Sᶜ e ∉ S := mem_compl.mp (exterior_port_mem heB)
          rw [← h2] at hport
          simpa [hport] using mem_border.mp heB
        exact (mem_compl.mp (mem_erase.mp hsub).2) hS
      simp [mem_border, h2, hportC he, hnot]
  have hroot {e : E} (he : e ∈ A) :
      ∃ d ∈ X ∩ border g (C e), d ≠ e ∧ d ∈ X ∩ star g u := by
    have hev := even_inter_border hx (C e)
    have hcard : 2 ≤ (X ∩ border g (C e)).card := by
      have hpos : 0 < (X ∩ border g (C e)).card := card_pos.mpr ⟨e, heCut he⟩
      obtain ⟨k, hk⟩ := hev
      omega
    obtain ⟨d, hdcut, hde⟩ :=
      Finset.exists_mem_ne (s := X ∩ border g (C e)) (by omega) e
    refine ⟨d, hdcut, hde, (mem_inter.mpr ⟨(mem_inter.mp hdcut).1, ?_⟩)⟩
    have hdB := mem_border.mp (mem_inter.mp hdcut).2
    have hdisj := (mem_clusters.mp (hCpart he)).2.2.2
    have hnotBothU : ¬ ((g d).1 ∈ U ∧ (g d).2 ∈ U) := by
      intro hboth
      exact disjoint_left.mp hdisj (mem_inter.mp hdcut).1
        (mem_across.mpr ⟨hboth.1, hboth.2, hdB⟩)
    have hout : (g d).1 ∉ U ∨ (g d).2 ∉ U := not_and_or.mp hnotBothU
    rcases hout with hout | hout
    · by_cases hd1 : (g d).1 = u
      · apply mem_star.mpr
        refine ⟨?_, .inl hd1⟩
        intro heq
        exact hdB (by rw [heq])
      · have hd1S : (g d).1 ∈ S := by
          by_contra hd1S
          exact hout (mem_erase.mpr ⟨hd1, mem_compl.mpr hd1S⟩)
        have hd2C : (g d).2 ∈ C e := by
          by_contra hd2C
          exact hdB (iff_of_false (fun hd1C => hout
            ((clusters g X U).le (hCpart he) hd1C)) hd2C)
        have hd2U := (clusters g X U).le (hCpart he) hd2C
        have hd2notS : (g d).2 ∉ S := mem_compl.mp (mem_erase.mp hd2U).2
        have hdS : d ∈ border g S := mem_border.mpr (by simp [hd1S, hd2notS])
        have hdA : d ∈ A := by rw [← hA]; exact mem_inter.mpr ⟨(mem_inter.mp hdcut).1, hdS⟩
        have hparts : C d = C e :=
          (clusters g X U).eq_of_mem_parts (hCpart hdA) (hCpart he)
            (hportC hdA) (by
              have hport : port g Sᶜ d = (g d).2 := by simp [port, hd1S]
              rwa [hport])
        exact False.elim (hC_ne hdA he hde hparts)
    · by_cases hd2 : (g d).2 = u
      · apply mem_star.mpr
        refine ⟨?_, .inr hd2⟩
        intro heq
        exact hdB (by rw [heq])
      · have hd2S : (g d).2 ∈ S := by
          by_contra hd2S
          exact hout (mem_erase.mpr ⟨hd2, mem_compl.mpr hd2S⟩)
        have hd1C : (g d).1 ∈ C e := by
          by_contra hd1C
          exact hdB (iff_of_false hd1C (fun hd2C => hout
            ((clusters g X U).le (hCpart he) hd2C)))
        have hd1U := (clusters g X U).le (hCpart he) hd1C
        have hd1notS : (g d).1 ∉ S := mem_compl.mp (mem_erase.mp hd1U).2
        have hdS : d ∈ border g S := mem_border.mpr (by simp [hd1notS, hd2S])
        have hdA : d ∈ A := by rw [← hA]; exact mem_inter.mpr ⟨(mem_inter.mp hdcut).1, hdS⟩
        have hparts : C d = C e :=
          (clusters g X U).eq_of_mem_parts (hCpart hdA) (hCpart he)
            (hportC hdA) (by
              have hport : port g Sᶜ d = (g d).1 := by simp [port, hd1notS]
              rwa [hport])
        exact False.elim (hC_ne hdA he hde hparts)
  choose r hrCut hrNe hr using fun e : ↥A => hroot e.property
  have hrInj : Function.Injective r := by
    intro e d hed
    by_contra hne
    have hborderE := (mem_inter.mp (hrCut e)).2
    have hborderD : r e ∈ border g (C d) := by
      rw [hed]
      exact (mem_inter.mp (hrCut d)).2
    have hrootEdge := (mem_inter.mp (hr e)).2
    have hneRoot : ∀ q ∈ A, u ∉ C q := fun q hq hmem =>
      (mem_erase.mp ((clusters g X U).le (hCpart hq) hmem)).1 rfl
    have hcommon : ((g (r e)).1 ∈ C e ∩ C d) ∨ ((g (r e)).2 ∈ C e ∩ C d) := by
      rcases (mem_star.mp hrootEdge).2 with h1 | h2
      · have h2E : (g (r e)).2 ∈ C e := by simpa [h1, hneRoot e e.property] using mem_border.mp hborderE
        have h2D : (g (r e)).2 ∈ C d := by simpa [h1, hneRoot d d.property] using mem_border.mp hborderD
        exact .inr (mem_inter.mpr ⟨h2E, h2D⟩)
      · have h1E : (g (r e)).1 ∈ C e := by simpa [h2, hneRoot e e.property] using mem_border.mp hborderE
        have h1D : (g (r e)).1 ∈ C d := by simpa [h2, hneRoot d d.property] using mem_border.mp hborderD
        exact .inl (mem_inter.mpr ⟨h1E, h1D⟩)
    have hEq : C e = C d := by
      rcases hcommon with hcommon | hcommon
      · exact (clusters g X U).eq_of_mem_parts (hCpart e.property) (hCpart d.property)
          (mem_inter.mp hcommon).1 (mem_inter.mp hcommon).2
      · exact (clusters g X U).eq_of_mem_parts (hCpart e.property) (hCpart d.property)
          (mem_inter.mp hcommon).1 (mem_inter.mp hcommon).2
    exact hC_ne e.property d.property (fun heq => hne (Subtype.ext heq)) hEq
  have hsub : univ.image r ⊆ X ∩ star g u := by
    intro d hd
    obtain ⟨e, _, rfl⟩ := mem_image.mp hd
    exact hr e
  calc
    4 = A.card := ha.symm
    _ = (univ.image r).card := by
      rw [card_image_of_injective _ hrInj]
      simp
    _ ≤ (X ∩ star g u).card := card_le_card hsub

#print axioms Separated.root_edges

end

end RailBridge.ShorePrice
