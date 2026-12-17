import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-!
# Induction by two disjoint swaps

If all marked labels are fixed points, an even permutation is a product of double swaps on unmarked labels.
-/

namespace EvenMoves

open Equiv Equiv.Perm Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem pair_step (S : Finset V) (hcard : S.card + 5 ≤ Fintype.card V)
    (p : Equiv.Perm V → Prop)
    (step : ∀ (a b c d : V), a ∉ S → b ∉ S → c ∉ S → d ∉ S →
      [a, b, c, d].Nodup → ∀ g, p g →
        p (Equiv.swap a b * Equiv.swap c d * g))
    (a b c d : V) (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S)
    (hab : a ≠ b) (hcd : c ≠ d) (g : Equiv.Perm V) (hg : p g) :
    p (Equiv.swap a b * Equiv.swap c d * g) := by
  by_cases hdistinct : [a, b, c, d].Nodup
  · exact step a b c d ha hb hc hd hdistinct g hg
  · let L : Finset V := [a, b, c, d].toFinset
    have hL : L.card ≤ 3 := by
      have hle : L.card ≤ 4 := by
        simpa [L] using List.toFinset_card_le [a, b, c, d]
      by_contra hn
      have heq : L.card = 4 := by omega
      have hdlen : [a, b, c, d].dedup.length = [a, b, c, d].length := by
        rw [← List.card_toFinset]
        simpa [L] using heq
      have hnodup : [a, b, c, d].Nodup := by
        apply List.dedup_eq_self.mp
        exact (List.dedup_sublist [a, b, c, d]).eq_of_length hdlen
      exact hdistinct hnodup
    let U := S ∪ L
    have hU : U.card + 2 ≤ Fintype.card V := by
      have hu := card_union_le S L
      dsimp [U]
      omega
    have hcomp : 1 < Uᶜ.card := by
      rw [card_compl]
      omega
    obtain ⟨e, heU, f, hfU, hef⟩ := one_lt_card.mp hcomp
    have ⟨heS, heL⟩ : e ∉ S ∧ e ∉ L := by simpa [U] using heU
    have ⟨hfS, hfL⟩ : f ∉ S ∧ f ∉ L := by simpa [U] using hfU
    have ⟨hea, heb, hec, hed⟩ : e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
      simpa [L] using heL
    have ⟨hfa, hfb, hfc, hfd⟩ : f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d := by
      simpa [L] using hfL
    have hae := Ne.symm hea
    have hbe := Ne.symm heb
    have hce := Ne.symm hec
    have hde := Ne.symm hed
    have haf := Ne.symm hfa
    have hbf := Ne.symm hfb
    have hcf := Ne.symm hfc
    have hdf := Ne.symm hfd
    have hfirst : p (Equiv.swap c d * Equiv.swap e f * g) := by
      apply step c d e f hc hd heS hfS
      · simp [hcd, hce, hde, hcf, hdf, hef]
      · exact hg
    have hsecond :
        p (Equiv.swap a b * Equiv.swap e f *
          (Equiv.swap c d * Equiv.swap e f * g)) := by
      apply step a b e f ha hb heS hfS
      · simp [hab, hae, hbe, haf, hbf, hef]
      · exact hfirst
    have hdisjoint : Disjoint (Equiv.swap e f) (Equiv.swap c d) := by
      rw [disjoint_iff_disjoint_support, support_swap hef, support_swap hcd]
      simp [hce, hde, hcf, hdf, Ne.symm hce, Ne.symm hde, Ne.symm hcf, Ne.symm hdf]
    have hcommute := hdisjoint.commute
    have heq : Equiv.swap a b * Equiv.swap e f *
        (Equiv.swap c d * Equiv.swap e f * g) =
        Equiv.swap a b * Equiv.swap c d * g := by
      calc
        Equiv.swap a b * Equiv.swap e f *
            (Equiv.swap c d * Equiv.swap e f * g) =
            Equiv.swap a b * (Equiv.swap e f * Equiv.swap c d) *
              Equiv.swap e f * g := by simp [mul_assoc]
        _ = Equiv.swap a b * (Equiv.swap c d * Equiv.swap e f) *
              Equiv.swap e f * g := by rw [hcommute.eq]
        _ = Equiv.swap a b * Equiv.swap c d * g := by simp [mul_assoc]
    rw [heq] at hsecond
    exact hsecond

/-- Double-swap induction for even permutations. -/
theorem double_induction (S : Finset V) (h : S.card + 5 ≤ Fintype.card V)
    (p : Equiv.Perm V → Prop) (hold : p 1)
    (step : ∀ (a b c d : V), a ∉ S → b ∉ S → c ∉ S → d ∉ S →
      [a, b, c, d].Nodup → ∀ g, p g →
        p (Equiv.swap a b * Equiv.swap c d * g))
    (g : Equiv.Perm V) (he : Equiv.Perm.sign g = 1)
    (hfix : ∀ i ∈ S, g i = i) : p g := by
  let C := {i : V // i ∉ S}
  have hinvariant : ∀ i, i ∉ S ↔ g i ∉ S := by
    intro i
    constructor
    · intro hi hgi
      have hggi := hfix (g i) hgi
      have hsame : g i = i := g.injective hggi
      exact hi (hsame ▸ hgi)
    · intro hgi hi
      exact hgi (by simpa [hfix i hi] using hi)
  have hmoved : ∀ i, g i ≠ i → i ∉ S := by
    intro i hgi hi
    exact hgi (hfix i hi)
  let gC : Equiv.Perm C := g.subtypePerm hinvariant
  have hsign : Equiv.Perm.sign gC = 1 := by
    rw [show Equiv.Perm.sign gC = Equiv.Perm.sign g from
      Equiv.Perm.sign_subtypePerm g hinvariant hmoved]
    exact he
  obtain ⟨l, hlprod, hlswap⟩ := (Equiv.Perm.truncSwapFactors gC).out
  have hmember : l.prod ∈ alternatingGroup C := by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    rw [hlprod]
    exact hsign
  obtain ⟨m, hlength⟩ :=
    (Equiv.Perm.prod_list_swap_mem_alternatingGroup_iff_even_length hlswap).mp hmember
  rw [← two_mul] at hlength
  have hind : ∀ (m : ℕ) (l : List (Equiv.Perm C)),
      (∀ q ∈ l, Equiv.Perm.IsSwap q) → l.length = 2 * m →
      p (Equiv.Perm.ofSubtype l.prod) := by
    intro m
    induction m with
    | zero =>
        intro l _ hlen
        have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
        subst l
        simpa using hold
    | succ m ih =>
        intro l hswap hlen
        cases l with
        | nil =>
          simp only [List.length_nil] at hlen
          omega
        | cons q l => cases l with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hlen
          omega
        | cons r l =>
          simp only [List.length_cons] at hlen
          obtain ⟨a, b, hab, hq⟩ := hswap q (by simp)
          obtain ⟨c, d, hcd, hr⟩ := hswap r (by simp)
          have htail : p (Equiv.Perm.ofSubtype l.prod) := by
            apply ih l
            · intro z hz
              exact hswap z (by simp [hz])
            · omega
          rw [List.prod_cons, List.prod_cons, hq, hr, map_mul, map_mul,
            ofSubtype_swap_eq, ofSubtype_swap_eq]
          exact pair_step S h p step a b c d a.2 b.2 c.2 d.2
            (fun hab' ↦ hab (Subtype.ext hab'))
            (fun hcd' ↦ hcd (Subtype.ext hcd')) _ htail
  have hp : p (Equiv.Perm.ofSubtype l.prod) := hind m l hlswap hlength
  rw [hlprod, Equiv.Perm.ofSubtype_subtypePerm hinvariant hmoved] at hp
  exact hp

#print axioms double_induction

end

end EvenMoves
