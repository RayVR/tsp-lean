import RootedClusters
import BridgeExchange

/-!
# Three colors for edges across laminar cuts

Process an edge before all edges strictly below it in the family.
At each end, one previous edge specifies a color to avoid.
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

private theorem end_color (hf : Laminar F) (S : Finset E) (c : E → Fin 3)
    (e : E) (hle : ∀ i ∈ S, depth F (d i) ≤ depth F (d e)) (v : V) :
    ∃ a : Fin 3, ∀ B ∈ F, v ∈ B → across d B e → (∃ j ∈ S, across d B j) →
      ∃ i ∈ S, across d B i ∧ c i = a := by
  classical
  let G := F.filter fun A => v ∈ A ∧ across d A e ∧ ∃ i ∈ S, across d A i
  by_cases hg : G.Nonempty
  · obtain ⟨A,hA,hmin⟩ := exists_min_image G card hg
    obtain ⟨ha,hv,_,i,hi,hc⟩ := mem_filter.mp hA
    refine ⟨c i, fun B hb hw he hj => ⟨i,hi,earlier_crosses hf (hle i hi) ?_ hb he hc,rfl⟩⟩
    rcases hf A ha B hb with h | h | h
    · exact h
    · rw [eq_of_subset_of_card_le h (hmin B (mem_filter.mpr ⟨hb,hw,he,hj⟩))]
    · exact False.elim (disjoint_left.mp h hv hw)
  exact ⟨0,fun B hb hv he hi => False.elim (hg ⟨B,mem_filter.mpr ⟨hb,hv,he,hi⟩⟩)⟩

/-- Each shore with two or more crossing edges has two different colors. -/
theorem laminar_colors [DecidableEq E] (hf : Laminar F) (d : E → V × V) (S : Finset E) :
    ∃ c : E → Fin 3, ∀ A ∈ F, ∀ a, (∀ i ∈ S, across d A i → c i = a) →
      (S.filter fun i => across d A i).card ≤ 1 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => 0,by simp⟩
    obtain ⟨e,he,hmax⟩ := exists_max_image S (fun i => depth F (d i)) hs
    let P := S.erase e
    obtain ⟨c,hc⟩ := ih P (erase_ssubset he)
    have hle (i) (hi : i ∈ P) := hmax i (mem_of_mem_erase hi)
    obtain ⟨a,ha⟩ := end_color hf P c e hle (d e).1
    obtain ⟨b,hb⟩ := end_color hf P c e hle (d e).2
    obtain ⟨k,hka,hkb⟩ := (by decide : ∀ a b : Fin 3, ∃ k, k ≠ a ∧ k ≠ b) a b
    let c' := fun i => if i = e then k else c i
    refine ⟨c',?_⟩
    intro A hA l hmono
    have hm (i) (hi : i ∈ P) (hx : across d A i) : c i = l := by
      simpa [c',(mem_erase.mp hi).1] using hmono i (mem_of_mem_erase hi) hx
    have hS : S = insert e P := (insert_erase he).symm
    rw [hS,filter_insert]
    split
    next hx =>
      have hk : k = l := by simpa [c'] using hmono e he hx
      have hn : ¬ ∃ j ∈ P, across d A j := by
        intro hj
        by_cases h : (d e).1 ∈ A
        · obtain ⟨i,hi,hiA,hcol⟩ := ha A hA h hx hj
          exact hka (hk.trans ((hm i hi hiA).symm.trans hcol))
        · have h' : (d e).2 ∈ A := by
            by_contra ho
            simp [across,h,ho] at hx
          obtain ⟨i,hi,hiA,hcol⟩ := hb A hA h' hx hj
          exact hkb (hk.trans ((hm i hi hiA).symm.trans hcol))
      have hz : (P.filter fun i => across d A i) = ∅ := by
        exact Finset.filter_eq_empty_iff.mpr fun i h k => hn ⟨i,h,k⟩
      simp [hz]
    next => exact hc A hA l hm

#print axioms laminar_colors
end RailBridge
