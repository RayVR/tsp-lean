import Prescribed.Rows
import Prescribed.Separators

/-!
# Choose all pairs at the separators

Different separator pairs have no common vertex. A vertex with only groups of one edge
can have any mark. Use one incident edge on each side of its separator.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}
variable {D : Finset E} {L : Finset (SearchGroup V E)} {c : SearchGroup V E}
    {v : V} {q : ℕ} {X : Fin (3*q) → Finset E}

variable {U : Finset V}

private theorem GateCut.cross_pair {Q K P : Finset V} (h : GateCut g r Q K P)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hv : v ∈ K) :
    ∃ N ⊆ star g v, N.card = 2 ∧ ∃ u ∈ Q, ∃ w ∈ P,
      (N ∩ star g u).Nonempty ∧ (N ∩ star g w).Nonempty := by
  have hh : v ∈ insert r K := mem_insert_of_mem hv
  obtain ⟨u,hu,_,a,ha⟩ := h.flip.exists_touch_far hg h6 hn hl hh
  obtain ⟨w,hw,_,b,hb⟩ := h.exists_touch_far hg h6 hn hl hh
  obtain ⟨hav,hau⟩ := mem_inter.mp ha
  obtain ⟨hbv,hbw⟩ := mem_inter.mp hb
  have hab : a ≠ b := by
    rintro rfl
    exact h.gap u hu w hw ⟨ne_of_mem_of_not_mem hu (fun h' => disjoint_left.mp h.nf h' hw),
      a,mem_inter.mpr ⟨hau,hbw⟩⟩
  exact ⟨{a,b},insert_subset hav (singleton_subset_iff.mpr hbv),card_pair hab,u,hu,w,hw,
    ⟨a,mem_inter.mpr ⟨by simp,hau⟩⟩,⟨b,mem_inter.mpr ⟨by simp,hbw⟩⟩⟩

theorem SearchGroups.separator_marks (h : SearchGroups g y U L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hd : LowEdges L D)
    (hc : ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P →
      ∃ v ∈ K, ∀ c ∈ L, c.center = v → c.edges.card ≤ 1) :
    ∃ M : V → Finset E, (∀ v, M v ⊆ star g v ∧ (M v).card = 2) ∧
      (∀ c ∈ L, c.center ∈ U → 2 ≤ c.edges.card →
        M c.center ⊆ star g c.center \ D ∧ (c.edges.card = 2 → M c.center = c.edges)) ∧
       ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P →
      ∃ v ∈ K, ∃ u ∈ Q, ∃ w ∈ P, (M v ∩ star g u).Nonempty ∧ (M v ∩ star g w).Nonempty := by
  obtain ⟨P,hP,hp⟩ := h.pairs hg hd
  let free (v) := ∀ c ∈ L, c.center = v → c.edges.card ≤ 1
  have choose_mark (v : V) : ∃ N ⊆ star g v, N.card = 2 ∧ (¬free v → N = P v) ∧
      (free v → ∀ A K B, GateCut g r A K B → y ∈ A → x ∈ B → v ∈ K →
        ∃ u ∈ A, ∃ w ∈ B, (N ∩ star g u).Nonempty ∧ (N ∩ star g w).Nonempty) := by
    by_cases hsel : free v ∧ ∃ A K B, GateCut g r A K B ∧ y ∈ A ∧ x ∈ B ∧ v ∈ K
    · obtain ⟨hf,A,K,B,hg',hy,_,hv⟩ := hsel
      obtain ⟨N,hN,hn',hw⟩ := hg'.cross_pair hg hl h6 hn hv
      refine ⟨N,hN,hn',fun hnf => (hnf hf).elim,?_⟩
      intro _ Q J R hj hy' _ hv'
      have heq : K = J := by
        by_contra ne
        exact disjoint_left.mp (hg'.pairs_disjoint hj hg h6 hn hl ne) hv hv'
      obtain ⟨rfl,_,rfl⟩ := hg'.eq_of_pair_eq hj hg h6 hn hl heq hy hy'
      exact hw
    exact ⟨P v,(hP v).1,(hP v).2,fun _ => rfl,fun hf A K B h ha hb hv =>
      (hsel ⟨hf,A,K,B,h,ha,hb,hv⟩).elim⟩
  choose M hm hm' hsame hcross using choose_mark
  refine ⟨M,fun v => ⟨hm v,hm' v⟩,?_,?_⟩
  · intro c hc' hu hs
    have hnf : ¬ free c.center := fun hf => (Nat.not_le_of_gt hs) (hf c hc' rfl)
    rw [hsame _ hnf]
    exact hp c hc' (Or.inl hu) hs
  intro A K B h' ha hb
  obtain ⟨v,hv,hf⟩ := hc A K B h' ha hb
  exact ⟨v,hv,hcross v hf A K B h' ha hb hv⟩

#print axioms SearchGroups.separator_marks

end
end RailBridge.Paired
