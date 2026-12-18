import Mathlib

/-!
# A longest path on three vertices

Apart from loops, arcs into the first vertex and out of the last vertex must meet the middle vertex.
The neighbors of the middle vertex thus form a closed set.
-/

namespace HalfCuts

open Finset

theorem three_vertex_path {I : Type} [Fintype I] [DecidableEq I] (R : I → I → Prop)
    (hn : 3 ≤ Fintype.card I)
    (hc : ∀ S : Finset I, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, R i j) :
    ∃ a b c, [a, b, c].Nodup ∧ R a b ∧ R b c := by
  classical
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let a : I := Classical.choice inferInstance
  have hsingle (i : I) : ({i} : Finset I) ≠ univ := by
    intro h
    have := congrArg Finset.card h
    simp at this
    omega
  obtain ⟨i, hi, b, hba, hib⟩ := hc {a} (singleton_nonempty a) (hsingle a)
  have hia : i = a := by simpa using hi
  subst i
  have hab : R a b := hib
  have hba' : b ≠ a := by simpa using hba
  obtain ⟨i, hi, c, hcb, hic⟩ := hc {b} (singleton_nonempty b) (hsingle b)
  have hib : i = b := by simpa using hi
  subst i
  have hbc : R b c := hic
  have hcb' : c ≠ b := by simpa using hcb
  by_cases hca : c = a
  · subst c
    have hp : ({a, b} : Finset I) ≠ univ := by
      intro h
      have := congrArg Finset.card h
      have hpcard : ({a, b} : Finset I).card = 2 := by simp [hba', Ne.symm hba']
      rw [hpcard, card_univ] at this
      omega
    obtain ⟨i, hi, d, hd, hid⟩ := hc {a, b} (by simp) hp
    simp only [mem_insert, mem_singleton] at hi
    have hda : d ≠ a := by intro h; subst d; exact hd (by simp)
    have hdb : d ≠ b := by intro h; subst d; exact hd (by simp)
    rcases hi with hai | hib
    · subst i
      exact ⟨b, a, d, by simp [hba', hda, hdb, Ne.symm hda, Ne.symm hdb], hbc, hid⟩
    · subst i
      exact ⟨a, b, d, by simp [hba', hda, hdb, Ne.symm hba', Ne.symm hda, Ne.symm hdb], hab, hid⟩
  · exact ⟨a, b, c, by simp [hba', hcb', hca, Ne.symm hba', Ne.symm hcb', Ne.symm hca], hab, hbc⟩

private theorem terminal_back {I : Type} [Fintype I] [DecidableEq I]
    (R : I → I → Prop) (hn : 4 ≤ Fintype.card I)
    (hc : ∀ S : Finset I, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, R i j)
    (hno : ¬ ∃ a b c d, [a, b, c, d].Nodup ∧ R a b ∧ R b c ∧ R c d)
    {a b c : I} (hd : [a, b, c].Nodup) (hab : R a b) (hbc : R b c) :
    R c b ∧ ∀ d, R c d → d = c ∨ d = b := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
    List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hd
  have hcycle : ¬ R c a := by
    intro hca
    have hp : ({a, b, c} : Finset I) ≠ univ := by
      intro h
      have hh := congrArg Finset.card h
      have hcard : ({a, b, c} : Finset I).card = 3 := by simp [hd]
      rw [hcard, card_univ] at hh
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := hc {a, b, c} (by simp) hp
    simp only [mem_insert, mem_singleton] at hi
    have hja : j ≠ a := fun h ↦ hj (h ▸ by simp)
    have hjb : j ≠ b := fun h ↦ hj (h ▸ by simp)
    have hjc : j ≠ c := fun h ↦ hj (h ▸ by simp)
    rcases hi with hai | hib | hic
    · subst i
      have hnd : [b, c, a, j].Nodup := by
        simp [hd, hja, hjb, hjc, Ne.symm hd.1.1, Ne.symm hd.1.2,
          Ne.symm hd.2, Ne.symm hja, Ne.symm hjb, Ne.symm hjc]
      exact hno ⟨b, c, a, j, hnd, hbc, hca, hij⟩
    · subst i
      have hnd : [c, a, b, j].Nodup := by
        simp [hd, hja, hjb, hjc, Ne.symm hd.1.1, Ne.symm hd.1.2,
          Ne.symm hd.2, Ne.symm hja, Ne.symm hjb, Ne.symm hjc]
      exact hno ⟨c, a, b, j, hnd, hca, hab, hij⟩
    · subst i
      have hnd : [a, b, c, j].Nodup := by
        simp [hd, hja, hjb, hjc, Ne.symm hja, Ne.symm hjb, Ne.symm hjc]
      exact hno ⟨a, b, c, j, hnd, hab, hbc, hij⟩
  have hout (d : I) (hcd : R c d) : d = c ∨ d = b := by
    by_cases hdc : d = c
    · exact Or.inl hdc
    by_cases hdb : d = b
    · exact Or.inr hdb
    by_cases hda : d = a
    · exact (hcycle (hda ▸ hcd)).elim
    have had : a ≠ d := Ne.symm hda
    have hbd : b ≠ d := Ne.symm hdb
    have hcd' : c ≠ d := Ne.symm hdc
    have hnd : [a, b, c, d].Nodup := by simp [hd, had, hbd, hcd']
    exact (hno ⟨a, b, c, d, hnd, hab, hbc, hcd⟩).elim
  have hsingle : ({c} : Finset I) ≠ univ := by
    intro h
    have hh := congrArg Finset.card h
    simp at hh
    omega
  obtain ⟨i, hi, d, hdout, hid⟩ := hc {c} (singleton_nonempty c) hsingle
  have hic : i = c := by simpa using hi
  subst i
  have hcd : R c d := hid
  have hdc : d ≠ c := by simpa using hdout
  exact ⟨(hout d hcd).resolve_left hdc ▸ hcd, hout⟩

theorem short_star {I : Type} [Fintype I] [DecidableEq I] (R : I → I → Prop)
    (hn : 4 ≤ Fintype.card I) (hr : ∀ i, R i i)
    (hc : ∀ S : Finset I, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, R i j)
    (hno : ¬ ∃ a b c d, [a, b, c, d].Nodup ∧ R a b ∧ R b c ∧ R c d) :
    ∃ b, ∀ i, R b i ∧ R i b := by
  classical
  obtain ⟨a, b, c, hd, hab, hbc⟩ := three_vertex_path R (by omega) hc
  have habn : a ≠ b := by
    intro h; subst b; simp at hd
  have hacn : a ≠ c := by
    intro h; subst c; simp at hd
  have hbcn : b ≠ c := by
    intro h; subst c; simp at hd
  obtain ⟨hcb, _⟩ := terminal_back R hn hc hno hd hab hbc
  have hcrev : ∀ S : Finset I, S.Nonempty → S ≠ univ →
      ∃ i ∈ S, ∃ j ∉ S, R j i := by
    intro S hne hp
    have hcne : Sᶜ.Nonempty := by
      simpa [Finset.Nonempty, eq_univ_iff_forall] using hp
    have hcp : Sᶜ ≠ univ := (compl_ne_univ_iff_nonempty S).2 hne
    obtain ⟨j, hj, i, hi, hji⟩ := hc Sᶜ hcne hcp
    refine ⟨i, ?_, j, ?_, hji⟩
    · simpa using hi
    · simpa using hj
  have hnorev : ¬ ∃ a b c d, [a, b, c, d].Nodup ∧
      R b a ∧ R c b ∧ R d c := by
    rintro ⟨i, j, k, l, hnd, hji, hkj, hlk⟩
    apply hno
    refine ⟨l, k, j, i, ?_, hlk, hkj, hji⟩
    simpa [ne_comm] using hnd.reverse
  have hdrev : [c, b, a].Nodup := by
    simp [habn, hacn, hbcn, Ne.symm habn, Ne.symm hacn, Ne.symm hbcn]
  obtain ⟨hba, _⟩ := terminal_back (fun i j ↦ R j i) hn hcrev hnorev hdrev hbc hab
  have hback (x : I) (hxb : x ≠ b) (hbx : R b x) :
      R x b ∧ ∀ y, R x y → y = x ∨ y = b := by
    by_cases hxa : x = a
    · subst x
      exact terminal_back R hn hc hno hdrev hcb hba
    · have hnd : [a, b, x].Nodup := by
        simp [habn, hxa, hxb, Ne.symm habn, Ne.symm hxa, Ne.symm hxb]
      exact terminal_back R hn hc hno hnd hab hbx
  let N : Finset I := univ.filter fun x ↦ R b x
  have hbN : b ∈ N := by simp [N, hr]
  have hclosed : ∀ x ∈ N, ∀ y, R x y → y ∈ N := by
    intro x hx y hxy
    have hbx : R b x := by simpa [N] using hx
    by_cases hxb : x = b
    · subst x; simpa [N] using hxy
    rcases (hback x hxb hbx).2 y hxy with rfl | rfl
    · exact hx
    · exact hbN
  have hNuniv : N = univ := by
    by_contra hp
    obtain ⟨x, hx, y, hy, hxy⟩ := hc N ⟨b, hbN⟩ hp
    exact hy (hclosed x hx y hxy)
  refine ⟨b, fun i ↦ ?_⟩
  have hiN : i ∈ N := hNuniv.symm ▸ mem_univ i
  have hbi : R b i := (mem_filter.mp hiN).2
  refine ⟨hbi,?_⟩
  by_cases hib : i = b
  · subst i; exact hr b
  exact (hback i hib hbi).1

#print axioms three_vertex_path
#print axioms short_star

end HalfCuts
