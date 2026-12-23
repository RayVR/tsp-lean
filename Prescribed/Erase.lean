import Prescribed.Separators

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y w : V} {Q K P : Finset V}

theorem joins_erase_three (hg : Quartic g) (h6 : SixCuts g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hyr : y ≠ r) (hyx : y ≠ x) :
    Joins g univ (((univ.erase r).erase x).erase y) := by
  let U : Finset V := ((univ.erase r).erase x).erase y
  rw [joins_iff_cut]
  intro A hA hAU hd
  let Q : Finset V := U \ A
  let K : Finset V := {x, y}
  let P : Finset V := A
  have hQ : Q.Nonempty := by
    obtain ⟨v, hvU, hvA⟩ := exists_of_ssubset hAU
    exact ⟨v, mem_sdiff.mpr ⟨hvU, hvA⟩⟩
  have hP : P.Nonempty := hA
  have hgate : GateCut g r Q K P := by
    refine ⟨by rw [show K = {x, y} from rfl, card_pair hyx.symm], hQ, hP,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Q, U]
    · simp [K, hx.1, hyr.symm]
    · intro hrA
      have hrU := hAU.subset hrA
      simp [U] at hrU
    · exact disjoint_left.mpr fun v hq hk => by
        have hvU := (mem_sdiff.mp hq).1
        simp [U, K] at hvU hk
        tauto
    · exact disjoint_left.mpr fun v hp hk => by
        have hvU := hAU.subset hp
        simp [U, K] at hvU hk
        tauto
    · exact disjoint_left.mpr fun _ hq hp => (mem_sdiff.mp hq).2 hp
    · intro v
      by_cases hvr : v = r
      · exact Or.inl hvr
      by_cases hvx : v = x
      · exact Or.inr (Or.inr (Or.inl (by simp [K, hvx])))
      by_cases hvy : v = y
      · exact Or.inr (Or.inr (Or.inl (by simp [K, hvy])))
      have hvU : v ∈ U := by simp [U, hvr, hvx, hvy]
      by_cases hvA : v ∈ A
      · exact Or.inr (Or.inr (Or.inr hvA))
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hvU, hvA⟩))
    · intro v hvQ z hzP hvz
      obtain ⟨e, he⟩ := hvz.2
      have hvU := (mem_sdiff.mp hvQ).1
      have hzU : z ∈ U := hAU.subset hzP
      have hvA : v ∉ A := (mem_sdiff.mp hvQ).2
      have hzA : z ∈ A := hzP
      have heA : e ∈ across g U A := by
        rcases star_inter_ends hvz.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [mem_across, h1, h2]
          exact ⟨hvU, hzU, by simp [hvA, hzA]⟩
        · rw [mem_across, h1, h2]
          exact ⟨hzU, hvU, by simp [hvA, hzA]⟩
      exact disjoint_left.mp hd (mem_univ e) heA
  exact hgate.core_independent hg h6 hn hl (mem_insert_self r K)
    (mem_insert_of_mem (by simp [K])) hx

theorem GateCut.erase_contact (h : GateCut g r Q K P) (hg : Quartic g)
    (h6 : SixCuts g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hn : 4 ≤ Fintype.card V) (hx : Touch g r x) (hxP : x ∈ P) (hwK : w ∈ K) :
    Joins g univ (insert w (P.erase x)) ∧ ∃ u ∈ P.erase x, Touch g w u := by
  have hKcard : (K.erase w).card = 1 := by
    rw [card_erase_of_mem hwK, h.size]
  obtain ⟨y, hyErase⟩ := card_eq_one.mp hKcard
  have hyMemErase : y ∈ K.erase w := by simp [hyErase]
  have hyK : y ∈ K := mem_of_mem_erase hyMemErase
  have hyw : y ≠ w := (mem_erase.mp hyMemErase).1
  have hKrep : K = {w, y} := by
    rw [← insert_erase hwK, hyErase]
  have hyr : y ≠ r := fun hyr => h.rk (hyr ▸ hyK)
  have hyx : y ≠ x := fun hyx => disjoint_left.mp h.fq hxP (hyx ▸ hyK)
  have hwr : w ≠ r := fun hwr => h.rk (hwr ▸ hwK)
  have hwx : w ≠ x := fun hwx => disjoint_left.mp h.fq hxP (hwx ▸ hwK)
  have hJ := joins_erase_three hg h6 hl hn hx hyr hyx
  let U : Finset V := ((univ.erase r).erase x).erase y
  let S : Finset V := insert w (P.erase x)
  have hSU : S ⊆ U := by
    intro v hvS
    rcases mem_insert.mp hvS with rfl | hvP
    · simp [U, hwr, hwx, hyw.symm]
    have hvP' := (mem_erase.mp hvP).2
    have hvr : v ≠ r := fun hvr => h.rf (hvr ▸ hvP')
    have hvx := (mem_erase.mp hvP).1
    have hvy : v ≠ y := fun hvy => disjoint_left.mp h.fq hvP' (hvy ▸ hyK)
    simp [U, hvr, hvx, hvy]
  have outside_near {v : V} (hvU : v ∈ U) (hvS : v ∉ S) : v ∈ Q := by
    rcases h.cover v with hvr | hvQ | hvK | hvP
    · subst v
      simp [U] at hvU
    · exact hvQ
    · rw [hKrep] at hvK
      rcases mem_insert.mp hvK with hvw | hvy
      · exact (hvS (by simp [S, hvw])).elim
      · have hvyeq := mem_singleton.mp hvy
        subst v
        simp [U] at hvU
    · by_cases hvx : v = x
      · subst v
        simp [U] at hvU
      · exact (hvS (mem_insert_of_mem (mem_erase.mpr ⟨hvx, hvP⟩))).elim
  have hJS : Joins g univ S := by
    intro a ha b hb f hf
    let F (v : V) := if v ∈ S then f v else f w
    have hF (e : E) (he : e ∈ univ ∩ inside g U) : F (g e).1 = F (g e).2 := by
      obtain ⟨h1U, h2U⟩ := mem_inside.mp (mem_inter.mp he).2
      by_cases h1S : (g e).1 ∈ S <;> by_cases h2S : (g e).2 ∈ S
      · simpa [F, h1S, h2S] using
          hf e (mem_inter.mpr ⟨mem_univ _, mem_inside.mpr ⟨h1S, h2S⟩⟩)
      · rcases mem_insert.mp h1S with h1w | h1P
        · simp [F, h1S, h2S, h1w]
        have h2Q := outside_near h2U h2S
        have ht := Touch.ends e (hl e)
        exact (h.gap _ h2Q _ (mem_erase.mp h1P).2 ht.symm).elim
      · rcases mem_insert.mp h2S with h2w | h2P
        · simp [F, h1S, h2S, h2w]
        have h1Q := outside_near h1U h1S
        exact (h.gap _ h1Q _ (mem_erase.mp h2P).2 (Touch.ends e (hl e))).elim
      · simp [F, h1S, h2S]
    have hFab := hJ a (hSU ha) b (hSU hb) F hF
    simpa [F, ha, hb] using hFab
  refine ⟨hJS, ?_⟩
  have hPtwo := h.far_two hg h6 hn hl
  have hPx : (P.erase x).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hxP]
    omega
  obtain ⟨u, huP⟩ := hPx
  have huw : u ≠ w := fun huw => disjoint_left.mp h.fq
    (mem_erase.mp huP).2 (huw ▸ hwK)
  have hss : ({w} : Finset V) ⊂ S := by
    refine ⟨by simp [S], ?_⟩
    intro hsub
    have : u ∈ ({w} : Finset V) := hsub (mem_insert_of_mem huP)
    exact huw (mem_singleton.mp this)
  have hcross := joins_iff_cut.mp hJS {w} (singleton_nonempty w) hss
  obtain ⟨e, _, he⟩ := not_disjoint_iff.mp hcross
  obtain ⟨h1S, h2S, hsep⟩ := mem_across.mp he
  by_cases h1w : (g e).1 = w
  · have h2w : (g e).2 ≠ w := by
      intro h2w
      exact hsep (by simp [h1w, h2w])
    have h2P : (g e).2 ∈ P.erase x :=
      (mem_insert.mp h2S).resolve_left h2w
    exact ⟨(g e).2, h2P, h1w ▸ Touch.ends e (hl e)⟩
  · have h2w : (g e).2 = w := by
      simpa [h1w] using hsep
    have h1P : (g e).1 ∈ P.erase x :=
      (mem_insert.mp h1S).resolve_left h1w
    exact ⟨(g e).1, h1P, h2w ▸ (Touch.ends e (hl e)).symm⟩

#print axioms joins_erase_three
#print axioms GateCut.erase_contact

end
end RailBridge.Paired
