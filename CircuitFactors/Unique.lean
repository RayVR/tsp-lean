import MarkedShores
import MarkedAtoms
import RootCutLevels
import CycleMidpoint.Blocks
import Prescribed.Separators

namespace RailBridge.Paired
open Finset Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private theorem core_erase (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) (U : Finset V) :
    (univ \ star g v) ∩ border g (U.erase v) =
      (univ \ star g v) ∩ border g U := by
  ext e
  simp only [mem_inter, mem_sdiff, mem_univ, true_and]
  constructor <;> rintro ⟨hn, he⟩ <;>
    have hnv := hn <;>
    rw [CycleMidpoint.star_iff hl, not_or] at hnv <;>
    exact ⟨hn, by simpa [mem_border, hnv.1, hnv.2] using he⟩

omit [Fintype V] in
private theorem star_corner_tt (hl : ∀ e, (g e).1 ≠ (g e).2) {v : V}
    {S T : Finset V} (hs : v ∈ S) (ht : v ∈ T) :
    star g v ∩ border g ((S ∩ T).erase v) =
      star g v \ ((border g S ∩ star g v) ∪ (border g T ∩ star g v)) := by
  ext e
  rcases hge : g e with ⟨x,y⟩
  have hxy : x ≠ y := by simpa [hge] using hl e
  simp [CycleMidpoint.star_iff hl, mem_border, hs, ht, hge]
  aesop

omit [Fintype V] in
private theorem star_corner_tf (hl : ∀ e, (g e).1 ≠ (g e).2) {v : V}
    {S T : Finset V} (hs : v ∈ S) (ht : v ∉ T) :
    star g v ∩ border g (S ∩ T) =
      (border g T ∩ star g v) \ (border g S ∩ star g v) := by
  ext e
  rcases hge : g e with ⟨x,y⟩
  have hxy : x ≠ y := by simpa [hge] using hl e
  simp [CycleMidpoint.star_iff hl, mem_border, hs, ht, hge]
  aesop

omit [Fintype V] in
private theorem star_corner_ft (hl : ∀ e, (g e).1 ≠ (g e).2) {v : V}
    {S T : Finset V} (hs : v ∉ S) (ht : v ∈ T) :
    star g v ∩ border g (S ∩ T) =
      (border g S ∩ star g v) \ (border g T ∩ star g v) := by
  ext e
  rcases hge : g e with ⟨x,y⟩
  have hxy : x ≠ y := by simpa [hge] using hl e
  simp [CycleMidpoint.star_iff hl, mem_border, hs, ht, hge]
  aesop

omit [Fintype V] in
private theorem star_corner_ff (hl : ∀ e, (g e).1 ≠ (g e).2) {v : V}
    {S T : Finset V} (hs : v ∉ S) (ht : v ∉ T) :
    star g v ∩ border g (S ∩ T) =
      border g S ∩ border g T ∩ star g v := by
  ext e
  rcases hge : g e with ⟨x,y⟩
  have hxy : x ≠ y := by simpa [hge] using hl e
  simp [CycleMidpoint.star_iff hl, mem_border, hs, ht, hge]
  aesop

private theorem corner_bounds (hg : Quartic g) (h6 : SixCuts g) {v : V}
    {U : Finset V} (hne : U.Nonempty) (hcomp : 4 ≤ Uᶜ.card)
    (hstar : (star g v ∩ border g U).card = 1) :
    3 ≤ ((univ \ star g v) ∩ border g U).card ∧
      (U.card ≠ 1 → 5 ≤ ((univ \ star g v) ∩ border g U).card) := by
  have hunion :
      (star g v ∩ border g U) ∪ ((univ \ star g v) ∩ border g U) = border g U := by
    ext e
    simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  have hdisj : Disjoint (star g v ∩ border g U)
      ((univ \ star g v) ∩ border g U) := by
    refine Finset.disjoint_left.mpr ?_
    rintro e he₁ he₂
    exact (mem_sdiff.mp (mem_inter.mp he₂).1).2 (mem_inter.mp he₁).1
  have hcard : (border g U).card =
      1 + ((univ \ star g v) ∩ border g U).card := by
    calc
      (border g U).card =
          ((star g v ∩ border g U) ∪ ((univ \ star g v) ∩ border g U)).card :=
        congrArg card hunion.symm
      _ = (star g v ∩ border g U).card +
          ((univ \ star g v) ∩ border g U).card := card_union_of_disjoint hdisj
      _ = 1 + ((univ \ star g v) ∩ border g U).card := by rw [hstar]
  by_cases hsingle : U.card = 1
  · obtain ⟨u, rfl⟩ := card_eq_one.mp hsingle
    have hborder : border g {u} = star g u := by
      ext e
      simp [border, star]
    have hfull : (border g {u}).card = 4 := by rw [hborder, hg.degree]
    omega
  · have htwo : 2 ≤ U.card := by
      have := hne.card_pos
      omega
    have hfull : 6 ≤ (border g U).card := by
      rw [card_border_boundary]
      exact h6 U htwo (by omega)
    omega

omit [Fintype V] in
private theorem core_card_of {v : V} {U : Finset V}
    (hfull : (border g U).card = 6)
    (hstar : (border g U ∩ star g v).card = 2) :
    ((univ \ star g v) ∩ border g U).card = 4 := by
  have hunion :
      (border g U ∩ star g v) ∪ ((univ \ star g v) ∩ border g U) = border g U := by
    ext e
    simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  have hdisj : Disjoint (border g U ∩ star g v)
      ((univ \ star g v) ∩ border g U) := by
    refine Finset.disjoint_left.mpr ?_
    rintro e he₁ he₂
    exact (mem_sdiff.mp (mem_inter.mp he₂).1).2 (mem_inter.mp he₁).2
  have hcard := card_union_of_disjoint hdisj
  rw [hunion, hfull, hstar] at hcard
  omega

omit [Fintype V] in
private theorem erase_union_not {v : V} {A B U : Finset V}
    (ha : A.card = 1) (hb : B.card = 1) (hu : A ∪ B = U.erase v)
    (hU : 4 ≤ U.card) : False := by
  have hle : (U.erase v).card ≤ 2 := by
    rw [← hu]
    exact (card_union_le A B).trans (by omega)
  by_cases hv : v ∈ U
  · rw [card_erase_of_mem hv] at hle
    omega
  · rw [erase_eq_of_not_mem hv] at hle
    omega

theorem six_pair_unique (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (v : V) (S T : Finset V)
    (hs : 4 ≤ S.card) (hsc : 4 ≤ Sᶜ.card)
    (ht : 4 ≤ T.card) (htc : 4 ≤ Tᶜ.card)
    (hds : (border g S).card = 6) (hdt : (border g T).card = 6)
    (hsv : (border g S ∩ star g v).card = 2)
    (htv : (border g T ∩ star g v).card = 2) :
    (border g S ∩ border g T ∩ star g v).card ≠ 1 := by
  intro hone
  let AS := border g S ∩ star g v
  let AT := border g T ∩ star g v
  have hAS : AS.card = 2 := hsv
  have hAT : AT.card = 2 := htv
  have hmeet : (AS ∩ AT).card = 1 := by
    have heq : AS ∩ AT = border g S ∩ border g T ∩ star g v := by
      ext e
      simp only [AS, AT, mem_inter]
      tauto
    rw [heq]
    exact hone
  have h10 : (AS \ AT).card = 1 := by
    have hcard := card_sdiff_add_card_inter AS AT
    omega
  have h01 : (AT \ AS).card = 1 := by
    have hcard := card_sdiff_add_card_inter AT AS
    rw [inter_comm] at hcard
    omega
  have hunion : (AS ∪ AT).card = 3 := by
    have hcard := card_union_add_card_inter AS AT
    omega
  have hsub : AS ∪ AT ⊆ star g v := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact (mem_inter.mp he).2
    · exact (mem_inter.mp he).2
  have h00 : (star g v \ (AS ∪ AT)).card = 1 := by
    rw [card_sdiff hsub, hg.degree, hunion]
  let Ctt := (S ∩ T).erase v
  let Ctf := (S ∩ Tᶜ).erase v
  let Cft := (Sᶜ ∩ T).erase v
  let Cff := (Sᶜ ∩ Tᶜ).erase v
  have hcorners :
      (star g v ∩ border g Ctt).card = 1 ∧
      (star g v ∩ border g Ctf).card = 1 ∧
      (star g v ∩ border g Cft).card = 1 ∧
      (star g v ∩ border g Cff).card = 1 := by
    by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show Ctt = (S ∩ T).erase v by rfl, star_corner_tt hl hvS hvT]
        exact h00
      · rw [show Ctf = S ∩ Tᶜ by simp [Ctf, hvS, hvT],
          star_corner_tf hl hvS (by simpa using hvT)]
        simpa [AS, AT, Uniform.border_compl] using h01
      · rw [show Cft = Sᶜ ∩ T by simp [Cft, hvS, hvT],
          star_corner_ft hl (by simpa using hvS) hvT]
        simpa [AS, AT, Uniform.border_compl] using h10
      · rw [show Cff = Sᶜ ∩ Tᶜ by simp [Cff, hvS, hvT],
          star_corner_ff hl (by simpa using hvS) (by simpa using hvT)]
        simpa [Uniform.border_compl] using hone
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show Ctt = S ∩ T by simp [Ctt, hvS, hvT], star_corner_tf hl hvS hvT]
        exact h01
      · rw [show Ctf = (S ∩ Tᶜ).erase v by rfl,
          star_corner_tt hl hvS (by simpa using hvT)]
        simpa [AS, AT, Uniform.border_compl] using h00
      · rw [show Cft = Sᶜ ∩ T by simp [Cft, hvS, hvT],
          star_corner_ff hl (by simpa using hvS) hvT]
        simpa [Uniform.border_compl] using hone
      · rw [show Cff = Sᶜ ∩ Tᶜ by simp [Cff, hvS, hvT],
          star_corner_ft hl (by simpa using hvS) (by simpa using hvT)]
        simpa [AS, AT, Uniform.border_compl] using h10
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show Ctt = S ∩ T by simp [Ctt, hvS, hvT], star_corner_ft hl hvS hvT]
        exact h10
      · rw [show Ctf = S ∩ Tᶜ by simp [Ctf, hvS, hvT],
          star_corner_ff hl hvS (by simpa using hvT)]
        simpa [Uniform.border_compl] using hone
      · rw [show Cft = (Sᶜ ∩ T).erase v by rfl,
          star_corner_tt hl (by simpa using hvS) hvT]
        simpa [AS, AT, Uniform.border_compl] using h00
      · rw [show Cff = Sᶜ ∩ Tᶜ by simp [Cff, hvS, hvT],
          star_corner_tf hl (by simpa using hvS) (by simpa using hvT)]
        simpa [AS, AT, Uniform.border_compl] using h01
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show Ctt = S ∩ T by simp [Ctt, hvS, hvT], star_corner_ff hl hvS hvT]
        exact hone
      · rw [show Ctf = S ∩ Tᶜ by simp [Ctf, hvS, hvT],
          star_corner_ft hl hvS (by simpa using hvT)]
        simpa [AS, AT, Uniform.border_compl] using h10
      · rw [show Cft = Sᶜ ∩ T by simp [Cft, hvS, hvT],
          star_corner_tf hl (by simpa using hvS) hvT]
        simpa [AS, AT, Uniform.border_compl] using h01
      · rw [show Cff = (Sᶜ ∩ Tᶜ).erase v by rfl,
          star_corner_tt hl (by simpa using hvS) (by simpa using hvT)]
        simpa [AS, AT, Uniform.border_compl] using h00
  obtain ⟨hCtt, hCtf, hCft, hCff⟩ := hcorners
  have nonempty_of_star {U : Finset V}
      (hU : (star g v ∩ border g U).card = 1) : U.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hU
    simp [border] at hU
  have hneCtt : Ctt.Nonempty := nonempty_of_star hCtt
  have hneCtf : Ctf.Nonempty := nonempty_of_star hCtf
  have hneCft : Cft.Nonempty := nonempty_of_star hCft
  have hneCff : Cff.Nonempty := nonempty_of_star hCff
  have hcompCtt : 4 ≤ Cttᶜ.card := by
    apply hsc.trans
    apply card_le_card
    intro x hx
    simp only [mem_compl] at hx ⊢
    intro hxc
    exact hx (mem_inter.mp (mem_of_mem_erase hxc)).1
  have hcompCtf : 4 ≤ Ctfᶜ.card := by
    apply hsc.trans
    apply card_le_card
    intro x hx
    simp only [mem_compl] at hx ⊢
    intro hxc
    exact hx (mem_inter.mp (mem_of_mem_erase hxc)).1
  have hcompCft : 4 ≤ Cftᶜ.card := by
    apply hs.trans
    apply card_le_card
    intro x hx
    simp only [mem_compl] at hx ⊢
    intro hxc
    exact (mem_compl.mp (mem_inter.mp (mem_of_mem_erase hxc)).1) hx
  have hcompCff : 4 ≤ Cffᶜ.card := by
    apply hs.trans
    apply card_le_card
    intro x hx
    simp only [mem_compl] at hx ⊢
    intro hxc
    exact (mem_compl.mp (mem_inter.mp (mem_of_mem_erase hxc)).1) hx
  have hbCtt := corner_bounds hg h6 hneCtt hcompCtt hCtt
  have hbCtf := corner_bounds hg h6 hneCtf hcompCtf hCtf
  have hbCft := corner_bounds hg h6 hneCft hcompCft hCft
  have hbCff := corner_bounds hg h6 hneCff hcompCff hCff
  let F := univ \ star g v
  have hcoreS : (F ∩ border g S).card = 4 := by
    exact core_card_of hds hsv
  have hcoreT : (F ∩ border g T).card = 4 := by
    exact core_card_of hdt htv
  have hcoreTc : (F ∩ border g Tᶜ).card = 4 := by
    simpa [Uniform.border_compl] using hcoreT
  have hcoreCtt : F ∩ border g Ctt = F ∩ border g (S ∩ T) := by
    simpa [F, Ctt] using core_erase hl v (S ∩ T)
  have hcoreCtf : F ∩ border g Ctf = F ∩ border g (S ∩ Tᶜ) := by
    simpa [F, Ctf] using core_erase hl v (S ∩ Tᶜ)
  have hcoreCff : F ∩ border g Cff = F ∩ border g (S ∪ T) := by
    calc
      F ∩ border g Cff = F ∩ border g (Sᶜ ∩ Tᶜ) := by
        simpa [F, Cff] using core_erase hl v (Sᶜ ∩ Tᶜ)
      _ = F ∩ border g (S ∪ T) := by
        rw [show Sᶜ ∩ Tᶜ = (S ∪ T)ᶜ by ext; simp, Uniform.border_compl]
  have hcoreCft : F ∩ border g Cft = F ∩ border g (S ∪ Tᶜ) := by
    calc
      F ∩ border g Cft = F ∩ border g (Sᶜ ∩ T) := by
        simpa [F, Cft] using core_erase hl v (Sᶜ ∩ T)
      _ = F ∩ border g (S ∪ Tᶜ) := by
        rw [show Sᶜ ∩ T = (S ∪ Tᶜ)ᶜ by ext; simp, Uniform.border_compl]
  have hpair₁ : (F ∩ border g Cff).card + (F ∩ border g Ctt).card ≤ 8 := by
    have hsubmod := Uniform.core_submod g F S T
    rw [← hcoreCff, ← hcoreCtt] at hsubmod
    omega
  have hpair₂ : (F ∩ border g Cft).card + (F ∩ border g Ctf).card ≤ 8 := by
    have hsubmod := Uniform.core_submod g F S Tᶜ
    rw [← hcoreCft, ← hcoreCtf] at hsubmod
    omega
  have honepair₁ : Cff.card = 1 ∨ Ctt.card = 1 := by
    by_contra hn
    push_neg at hn
    have hff : 5 ≤ (F ∩ border g Cff).card := by
      simpa [F] using hbCff.2 hn.1
    have htt : 5 ≤ (F ∩ border g Ctt).card := by
      simpa [F] using hbCtt.2 hn.2
    omega
  have honepair₂ : Cft.card = 1 ∨ Ctf.card = 1 := by
    by_contra hn
    push_neg at hn
    have hft : 5 ≤ (F ∩ border g Cft).card := by
      simpa [F] using hbCft.2 hn.1
    have htf : 5 ≤ (F ∩ border g Ctf).card := by
      simpa [F] using hbCtf.2 hn.2
    omega
  rcases honepair₁ with hff | htt <;> rcases honepair₂ with hft | htf
  · refine erase_union_not (v := v) hff hft (U := Sᶜ) ?_ hsc
    ext x
    simp [Cff, Cft]
    by_cases hx : x ∈ T <;> simp [hx]
  · refine erase_union_not (v := v) hff htf (U := Tᶜ) ?_ htc
    ext x
    simp [Cff, Ctf]
    by_cases hx : x ∈ S <;> simp [hx]
  · refine erase_union_not (v := v) htt hft (U := T) ?_ ht
    ext x
    simp [Ctt, Cft]
    by_cases hx : x ∈ S <;> simp [hx]
  · refine erase_union_not (v := v) htt htf (U := S) ?_ hs
    ext x
    simp [Ctt, Ctf]
    by_cases hx : x ∈ T <;> simp [hx]

#print axioms six_pair_unique

end RailBridge.Paired
