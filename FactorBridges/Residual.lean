import FactorBridges.Connectors
import FactorBridges.Multiplicity
import FactorBridges.FourTips

/-!
# Cut sizes after the first walk

Reserve one copy of the first factor and two copies of each connector.
The residual graph has at least four edges on each cut.
-/

namespace RailBridge.FactorBridges
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A K : Finset E}

def leftOver (A K : Finset E) (e : E) : ℕ :=
  if e ∈ A then 1 else if e ∈ K then 0 else 2

omit [Fintype V] in
theorem edges_left (g : E → V × V) (hK : K ⊆ Aᶜ) (U : Finset V) :
    (border (graph g (leftOver A K)) U).card + 2 * (K ∩ border g U).card =
      (border g U).card + (Aᶜ ∩ border g U).card := by
  rw [graph_cut]
  let S := border g U
  have hcard (T : Finset E) : (T ∩ S).card = ∑ e ∈ S, if e ∈ T then 1 else 0 := by
    rw [sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_comm]
  change (∑ e ∈ S, leftOver A K e) + 2 * (K ∩ S).card = S.card + (Aᶜ ∩ S).card
  rw [hcard K,hcard Aᶜ,card_eq_sum_ones S,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ K
  · simp [leftOver,he,mem_compl.mp (hK he)]
  by_cases ha : e ∈ A <;> simp [ha,he,leftOver]

omit [Fintype V] [DecidableEq V] in
theorem even_left (g : E → V × V) (he : EvenState g A) (K : Finset E) :
    EvenState (graph g (leftOver A K)) univ := by
  intro f
  rw [Fintype.sum_sigma,← he f]
  conv_rhs => rw [← univ_inter A,← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases ha : e ∈ A <;> by_cases hk : e ∈ K <;>
    simp [graph,leftOver,ha,hk,two_smul,CharTwo.add_self_eq_zero]

omit [Fintype V] in
theorem match_size (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hm : ∀ v, (K ∩ star g v).card ≤ 1) :
    (vertices g K).card = 2 * K.card := by
  rw [← sum_degrees hl,card_eq_sum_ones]
  exact sum_congr rfl fun v hv => le_antisymm
    (card_pos.mpr ((vertex_iff hl).mp hv)) (hm v)

omit [Fintype V] in
theorem match_cut (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hm : ∀ v, (K ∩ star g v).card ≤ 1) (U : Finset V) :
    (K ∩ border g U).card ≤ (U ∩ vertices g K).card := by
  let p (e : E) := if (g e).1 ∈ U then (g e).1 else (g e).2
  have hv (e) (he : e ∈ K ∩ border g U) :
      p e ∈ U ∩ vertices g K ∧ e ∈ K ∩ star g (p e) := by
    obtain ⟨hek,heu⟩ := mem_inter.mp he
    obtain ⟨hl',hr'⟩ := ends_mem (g := g) hek
    by_cases h : (g e).1 ∈ U
    · simp [p,h,hl',hek,star_left hl e]
    have h' : (g e).2 ∈ U := Classical.byContradiction fun hn =>
      mem_border.mp heu (iff_of_false h hn)
    simp [p,h,hr',hek,h',star_right hl e]
  apply card_le_card_of_injOn p (fun e he => (hv e he).1)
  intro i hi j hj h
  exact card_le_one_iff.mp (hm (p j)) (h ▸ (hv i hi).2) (hv j hj).2

private theorem small_cut (hg : Quartic g) (h6 : SixCuts g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : ∀ v, (A ∩ star g v).card = 2) (hK : K ⊆ Aᶜ) (ht : K.card ≤ 2)
    (hm : ∀ v, (K ∩ star g v).card ≤ 1)
    (U : Finset V) (hu : U.Nonempty) (hv : U ≠ univ)
    (hc : (border (graph g (leftOver A K)) U).card < 6) :
    (border (graph g (leftOver A K)) U).card = 4 ∧ 1 ≤ (U ∩ vertices g K).card ∧
      (2 ≤ U.card → 2 ≤ Uᶜ.card → 2 ≤ (U ∩ vertices g K).card) := by
  have hh := edges_left g hK U
  have hk : (K ∩ border g U).card ≤ 2 := (card_le_card inter_subset_left).trans ht
  have hb : (K ∩ border g U).card ≤ (Aᶜ ∩ border g U).card :=
    card_le_card (inter_subset_inter hK Subset.rfl)
  have hm' := match_cut hl hm U
  obtain ⟨k,hk'⟩ := even_border (even_left g (even_of_degree_two ha) K) U
  by_cases h : 2 ≤ U.card ∧ 2 ≤ Uᶜ.card
  · have hcut := h6 U h.1 h.2
    rw [← card_border_boundary] at hcut
    omega
  have hs : ∃ v, border g U = star g v := by
    by_cases h' : 2 ≤ U.card
    · have hpos : 0 < Uᶜ.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by simpa using hv))
      obtain ⟨v,he⟩ := card_eq_one.mp (show Uᶜ.card = 1 by omega)
      exact ⟨v,by rw [← one_border,← he]; ext; simp; tauto⟩
    have := card_pos.mpr hu
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
    exact ⟨v,one_border g v⟩
  obtain ⟨v,he⟩ := hs
  rw [he,hg.degree,other_factor hg ha] at hh
  rw [he] at hm'
  have := hm v
  omega


/-- The two walks use each residual copy once. -/
theorem divide_left (hg : Quartic g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (ha : ∀ v, (A ∩ star g v).card = 2) (hK : K ⊆ Aᶜ) (ht : K.card ≤ 2)
    (hm : ∀ v, (K ∩ star g v).card ≤ 1)
    (hs : K.card = 2 → ∃ u ∈ vertices g K, ∀ v ∈ vertices g K, v ≠ u →
      ∀ x ∈ star g v ∩ star g u, x ∈ A ∨ x ∈ K) :
    let H := graph g (leftOver A K)
    ∃ S, Connected H S ∧ EvenState H S ∧ Connected H Sᶜ ∧ EvenState H Sᶜ := by
  intro H
  let T := vertices g K
  have he : EvenState H univ := even_left g (even_of_degree_two ha) K
  have hcut := small_cut hg h6 hl ha hK ht hm
  have h4 (U : Finset V) (hu : U.Nonempty) (hv : U ≠ univ) : 4 ≤ (border H U).card := by
    by_cases h : (border H U).card < 6
    · exact (hcut U hu hv h).1.ge
    omega
  have heq : T.card = 2 * K.card := match_size hl hm
  by_cases h : K.card = 2
  · obtain ⟨u,hu,hp⟩ := hs h
    have hd : (border H {u}).card = 4 := by
      have hh := edges_left g hK {u}
      have h₁ := card_pos.mpr ((vertex_iff hl).mp hu)
      have h₂ := hm u
      rw [one_border g,hg.degree,other_factor hg ha] at hh
      change (border H {u}).card + _ = _ at hh
      omega
    apply four_tips he (fun p => hl p.1) T (by omega) u hu hd
    · intro v hv hne
      rw [show H = graph g (leftOver A K) from rfl,graph_stars]
      calc
        _ ≤ ∑ _e ∈ star g v ∩ star g u, 1 := by
          refine sum_le_sum fun e he => ?_
          rcases hp v hv hne e he with he|he
          · simp [leftOver,he]
          simp [leftOver,he,mem_compl.mp (hK he)]
        _ ≤ 1 := by simpa using h6.simple hg hn v u hne
    · exact h4
    intro U hu' hv hc hk
    have hc' := hcut U hu' hv hc
    have hU : U.card = 1 := by
      have hp := card_pos.mpr hu'
      have hcompl : 2 ≤ Uᶜ.card := by
        have hm : T ⊆ U ∩ T ∪ Uᶜ := by
          intro v hv
          by_cases h : v ∈ U <;> simp [h,hv]
        have hh := (card_le_card hm).trans (card_union_le _ _)
        omega
      by_contra hne
      exact absurd (hc'.2.2 (by omega) hcompl) (by change ¬ 2 ≤ (U ∩ T).card; omega)
    obtain ⟨v,rfl⟩ := card_eq_one.mp hU
    obtain ⟨w,hw⟩ := card_pos.mp hc'.2.1
    exact ⟨w,(mem_inter.mp hw).2,by rw [mem_singleton.mp (mem_inter.mp hw).1]⟩
  have hall : Connected H univ := by
    intro z hz i j
    by_contra hi
    let U := univ.filter fun v => z v = z i
    have hu : U ≠ univ := fun h => hi (mem_filter.mp (h.symm ▸ mem_univ j : j ∈ U)).2.symm
    have h := h4 U ⟨i, by simp [U]⟩ hu
    have h0 : border H U = ∅ := by ext e; simp [U, hz e (mem_univ _)]
    simp [h0] at h
  let a := fun v => if v ∈ T then 2 else 0
  have asum (U : Finset V) : ∑ v ∈ U, a v = (U ∩ T).card * 2 := by
    simp only [a,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]
  have ha' : ∑ v, a v ≤ 6 := by rw [asum,univ_inter]; omega
  obtain ⟨W,hW,hw⟩ := spare_rank hall a ha' (by
    intro U hu hv
    rw [asum]
    have hb := h4 U hu hv
    by_cases hh : (border H U).card < 6
    · have hl : 1 ≤ (U ∩ T).card := (hcut U hu hv hh).2.1
      omega
    omega)
  obtain ⟨S,_,_,hs,he',hc,hc'⟩ := spare_parity he W hW hw
  exact ⟨S,hs,he',hc,hc'⟩

#print axioms divide_left

end
end RailBridge.FactorBridges
