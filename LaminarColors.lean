import RootedClusters
import BridgeExchange

/-!
# Color pairs for edges across laminar cuts

Process each edge before all edges below it in the family.
Each edge keeps two colors so that each shore without all colors gets a new color.
-/

namespace RailBridge

open Finset RootedClusters

variable {V E : Type} [DecidableEq V] {F : Finset (Finset V)} {d : E → V × V}

private def depth (F : Finset (Finset V)) (p : V × V) : ℕ :=
  (F.filter fun A => p.1 ∈ A ∧ p.2 ∈ A).card

/-- The endpoints lie on different sides of the shore. -/
def across (d : E → V × V) (A : Finset V) (e : E) : Bool :=
  decide ((d e).1 ∈ A) != decide ((d e).2 ∈ A)

private theorem earlier_crosses (hf : Laminar F) {e i : E}
    (hle : depth F (d i) ≤ depth F (d e)) {A B : Finset V}
    (ha : A ⊆ B) (hb : B ∈ F) (he : across d B e) (hi : across d A i) :
    across d B i := by
  have aux (j : E) (S : Finset V) :
      across d S j ↔ ((d j).1 ∈ S ∧ (d j).2 ∉ S ∨ (d j).2 ∈ S ∧ (d j).1 ∉ S) := by
    by_cases h : (d j).1 ∈ S <;> by_cases k : (d j).2 ∈ S <;> simp [across,h,k]
  rw [aux] at he hi ⊢
  by_contra hn
  have hboth : (d i).1 ∈ B ∧ (d i).2 ∈ B := by
    rcases hi with h | h
    · exact ⟨ha h.1,Classical.byContradiction fun hy => hn (.inl ⟨ha h.1,hy⟩)⟩
    · exact ⟨Classical.byContradiction fun hx => hn (.inr ⟨ha h.1,hx⟩),ha h.1⟩
  apply Nat.not_lt_of_ge hle
  apply card_lt_card
  constructor
  · intro C hC
    obtain ⟨hc,hx,hy⟩ := mem_filter.mp hC
    have hsub : B ⊆ C := by
      rcases hf B hb C hc with h | h | h
      · exact h
      · exact False.elim (he.elim (fun z => z.2 (h hy)) (fun z => z.2 (h hx)))
      · exact False.elim (he.elim (fun z => disjoint_left.mp h z.1 hx)
          (fun z => disjoint_left.mp h z.1 hy))
    exact mem_filter.mpr ⟨hc,hsub hboth.1,hsub hboth.2⟩
  · intro h
    obtain ⟨_,hx,hy⟩ := mem_filter.mp (h (mem_filter.mpr ⟨hb,hboth⟩))
    exact he.elim (fun z => z.2 hy) (fun z => z.2 hx)

private theorem end_color (hf : Laminar F) (S : Finset E) {k : ℕ} (hk : 0 < k)
    (c : E → Finset (Fin k)) (e : E)
    (hle : ∀ i ∈ S, depth F (d i) ≤ depth F (d e)) (v : V) :
    ∃ a : Fin k, ∀ A ∈ F, v ∈ A → across d A e →
      (∃ x : Fin k, x ∉ (S.filter fun i => across d A i).biUnion c) →
      a ∉ (S.filter fun i => across d A i).biUnion c := by
  classical
  let G := F.filter fun A => v ∈ A ∧ across d A e ∧
    ∃ x : Fin k, x ∉ (S.filter fun i => across d A i).biUnion c
  by_cases hg : G.Nonempty
  · obtain ⟨B, hB, hmax⟩ := exists_max_image G card hg
    obtain ⟨hb, hv, hbe, a, ha⟩ := mem_filter.mp hB
    refine ⟨a, fun A hA hw hAe hx hmem => ha ?_⟩
    have hsub : A ⊆ B := by
      rcases hf A hA B hb with h | h | h
      · exact h
      · rw [eq_of_subset_of_card_le h (hmax A (mem_filter.mpr ⟨hA, hw, hAe, hx⟩))]
      · exact False.elim (disjoint_left.mp h hw hv)
    obtain ⟨i, hi, hai⟩ := mem_biUnion.mp hmem
    obtain ⟨hiS, hiA⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hiS, earlier_crosses hf (hle i hiS) hsub hb hbe hiA⟩, hai⟩
  · exact ⟨⟨0, hk⟩, fun A hA hv hAe hx => False.elim (hg ⟨A, mem_filter.mpr ⟨hA, hv, hAe, hx⟩⟩)⟩

/-- If a shore does not have a color `a`, the edge count plus one is less than `k`. -/
theorem laminar_colors [DecidableEq E] (hf : Laminar F) (d : E → V × V) (S : Finset E)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : E → Finset (Fin k), (∀ e, (c e).card ≤ 2) ∧
      ∀ A ∈ F, ∀ a : Fin k, (∀ i ∈ S, across d A i → a ∉ c i) →
        (S.filter fun i => across d A i).card + 1 < k := by
  classical
  have hinv : ∃ c : E → Finset (Fin k), (∀ e, (c e).card ≤ 2) ∧
      ∀ A ∈ F, (S.filter fun i => across d A i).Nonempty →
        (∃ a : Fin k, a ∉ (S.filter fun i => across d A i).biUnion c) →
        (S.filter fun i => across d A i).card + 1 ≤
          ((S.filter fun i => across d A i).biUnion c).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hs : S.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp hs]
        exact ⟨fun _ => ∅, by simp, by simp⟩
      obtain ⟨e, he, hmax⟩ := exists_max_image S (fun i => depth F (d i)) hs
      let P := S.erase e
      obtain ⟨c, hcard, hc⟩ := ih P (erase_ssubset he)
      have hle (i) (hi : i ∈ P) := hmax i (mem_of_mem_erase hi)
      have hk0 : 0 < k := by omega
      obtain ⟨a, ha⟩ := end_color hf P hk0 c e hle (d e).1
      obtain ⟨b, hb⟩ := end_color hf P hk0 c e hle (d e).2
      let b' : Fin k := if a = b then (if a = ⟨0, hk0⟩ then ⟨1, by omega⟩ else ⟨0, hk0⟩) else b
      have hab' : a ≠ b' := by
        dsimp [b']
        split_ifs <;> simp_all [Fin.ext_iff]
        omega
      let s : Finset (Fin k) := {a, b'}
      have hs_card : s.card = 2 := by
        rw [card_pair hab']
      have ha_s : a ∈ s := by simp [s]
      have hb_s : b ∈ s := by
        by_cases h : a = b
        · simpa [h] using ha_s
        · simp [s, b', h]
      let c' : E → Finset (Fin k) := fun i => if i = e then s else c i
      refine ⟨c', ?_, ?_⟩
      · intro i
        by_cases hi : i = e
        · simp [c', hi, hs_card]
        · simpa [c', hi] using hcard i
      · intro A hA hne ⟨x, hx⟩
        have hPeq : (P.filter fun i => across d A i).biUnion c' =
            (P.filter fun i => across d A i).biUnion c := by
          apply biUnion_congr rfl
          intro i hi
          simp [c', (mem_erase.mp (mem_filter.mp hi).1).1]
        have hS : S = insert e P := (insert_erase he).symm
        rw [hS, filter_insert] at hne hx ⊢
        by_cases heA : across d A e
        · rw [if_pos heA] at hne hx ⊢
          have heP : e ∉ P.filter fun i => across d A i := by
            intro h
            exact (mem_erase.mp (mem_filter.mp h).1).1 rfl
          have hU : (insert e (P.filter fun i => across d A i)).biUnion c' =
              s ∪ (P.filter fun i => across d A i).biUnion c := by
            rw [biUnion_insert, hPeq]
            simp [c']
          rw [hU] at hx ⊢
          rw [card_insert_of_not_mem heP]
          by_cases hPne : (P.filter fun i => across d A i).Nonempty
          · have hxP : ∃ y : Fin k, y ∉ (P.filter fun i => across d A i).biUnion c :=
              ⟨x, fun h => hx (mem_union_right s h)⟩
            have hih := hc A hA hPne hxP
            have hgain : ((P.filter fun i => across d A i).biUnion c).card + 1 ≤
                (s ∪ (P.filter fun i => across d A i).biUnion c).card := by
              by_cases h1 : (d e).1 ∈ A
              · have haP := ha A hA h1 heA hxP
                calc ((P.filter fun i => across d A i).biUnion c).card + 1
                    = (insert a ((P.filter fun i => across d A i).biUnion c)).card :=
                      (card_insert_of_not_mem haP).symm
                  _ ≤ (s ∪ (P.filter fun i => across d A i).biUnion c).card :=
                      card_le_card (insert_subset_iff.mpr ⟨mem_union_left _ ha_s, subset_union_right⟩)
              · have h2 : (d e).2 ∈ A := by
                  by_contra h2
                  simp [across, h1, h2] at heA
                have hbP := hb A hA h2 heA hxP
                calc ((P.filter fun i => across d A i).biUnion c).card + 1
                    = (insert b ((P.filter fun i => across d A i).biUnion c)).card :=
                      (card_insert_of_not_mem hbP).symm
                  _ ≤ (s ∪ (P.filter fun i => across d A i).biUnion c).card :=
                      card_le_card (insert_subset_iff.mpr ⟨mem_union_left _ hb_s, subset_union_right⟩)
            omega
          · have hPempty : (P.filter fun i => across d A i) = ∅ :=
              not_nonempty_iff_eq_empty.mp hPne
            simp [hPempty, hs_card]
        · rw [if_neg heA] at hne hx ⊢
          rw [hPeq] at hx ⊢
          exact hc A hA hne ⟨x, hx⟩
  obtain ⟨c, hcard, hbound⟩ := hinv
  refine ⟨c, hcard, fun A hA a ha => ?_⟩
  by_cases hne : (S.filter fun i => across d A i).Nonempty
  · have haU : a ∉ (S.filter fun i => across d A i).biUnion c := by
      intro hmem
      obtain ⟨i, hi, hai⟩ := mem_biUnion.mp hmem
      obtain ⟨hiS, hiA⟩ := mem_filter.mp hi
      exact ha i hiS hiA hai
    have hle := hbound A hA hne ⟨a, haU⟩
    have hlt : ((S.filter fun i => across d A i).biUnion c).card < k := by
      have h1 : (insert a ((S.filter fun i => across d A i).biUnion c)).card ≤ k := by
        simpa using card_le_univ (insert a ((S.filter fun i => across d A i).biUnion c))
      rw [card_insert_of_not_mem haU] at h1
      omega
    omega
  · have hempty : (S.filter fun i => across d A i) = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [hempty]
    omega

#print axioms laminar_colors
end RailBridge
