import UniformRank.Fourth
import UniformRank.Order
import UniformRank.Stars
import EulerBasis
import ThreeConnections
import IncidenceFlow

/-!
# A vertex order from the row weights

Order the vertices by the largest weight on each star.
When one entry of a row is large, both edges of the pair
lead to vertices with larger weights.
-/

namespace RailBridge.Paired
open Finset Matrix
open scoped Matrix Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → ℕ} {R : Matrix E E ℝ} {u : E → ℝ}

omit [DecidableEq V] in
private theorem rank_weights (w : V → ℝ) :
    ∃ o : V → ℕ, Function.Injective o ∧ ∀ v z, w v < w z → o v < o z := by
  let a (v : V) := toLex (w v,Fintype.equivFin V v)
  let o (v : V) := (univ.filter fun z => a z < a v).card
  have hs : ∀ v z, a v < a z → o v < o z := by
    intro v z hv
    apply card_lt_card
    exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hi).2 hv⟩,
      fun h => lt_irrefl (a v) (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hv⟩))).2⟩
  refine ⟨o,fun v z h => ?_,fun v z h => hs v z (Prod.Lex.toLex_lt_toLex.mpr (.inl h))⟩
  rcases lt_trichotomy (a v) (a z) with hv|hv|hv
  · exact (h.not_lt (hs _ _ hv)).elim
  · exact (Fintype.equivFin V).injective
      (congrArg (fun x => (ofLex x).2) hv)
  · exact (h.symm.not_lt (hs _ _ hv)).elim

omit [Fintype V] [DecidableEq E] in
private theorem other_endpoint (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : V) (e : E) : ∃ w, v ≠ w ∧ e ∈ star g w := by
  obtain ⟨h,h'⟩ := Turns.end_stars hl e
  by_cases hv : v = (g e).1
  · exact ⟨_,by rw [hv]; exact hl e,h'⟩
  · exact ⟨_,hv,h⟩

omit [Fintype V] in
private theorem unique_incidence {v w : V} {i j : E}
    (hs : (star g v ∩ star g w).card ≤ 1) (hiv : i ∈ star g v)
    (hiw : i ∈ star g w) (hjv : j ∈ star g v) (hne : i ≠ j) : j ∉ star g w :=
  fun hjw => hne (card_le_one.mp hs _ (mem_inter.mpr ⟨hiv,hiw⟩) _
    (mem_inter.mpr ⟨hjv,hjw⟩))

theorem incidence_total (hl : ∀ e, (g e).1 ≠ (g e).2) :
    (∑ v, (star g v).card) = 2 * Fintype.card E := by
  have he (e) : univ.filter (fun v => e ∈ star g v) = {(g e).1,(g e).2} := by
    ext v
    by_cases hv : (g e).1 = v
    · subst v; simp [star,hl e,Ne.symm (hl e)]
    simp [star,hv,Ne.symm hv,eq_comm]
  have h : (∑ v, (star g v).card) =
      ∑ e, (univ.filter fun v => e ∈ star g v).card := by
    simpa only [bipartiteAbove,bipartiteBelow,filter_mem_eq_inter,univ_inter] using
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := univ) (t := univ) (fun v e => e ∈ star g v)
  rw [h]
  simp [he,hl,mul_comm]

omit [Fintype V] in
/-- A large entry links a pair of edges to two later vertices. -/
private theorem two_up (hs : Rᵀ = R) (hr : R * R = 1)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : ∀ v w, v ≠ w → (star g v).card + z v = 4 → (star g w).card + z w = 4 →
      (star g v ∩ star g w).card ≤ 1)
    {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (hmax : ∀ v e, e ∈ star g v → u e ≤ w v)
    (hvec : ∀ v, ∃ z : E → ℝ, R *ᵥ z = z ∧
      ∀ e, |z e| = if e ∈ star g v then u e else 0)
    {v : V} (h4 : (star g v).card + z v = 4)
    (hsz : ∀ e ∈ star g v, ∀ t, e ∈ star g t → (star g t).card + z t = 4)
    {i j : E} (hi : i ∈ star g v) (hu : u i = w v)
    (hne : i ≠ j) (hp : 15/16 < R i j ^ 2) :
    ∃ a b, a ≠ b ∧ i ∈ star g a ∧ j ∈ star g v ∧ j ∈ star g b ∧ w v < w a ∧ w v < w b := by
  have bound {e f} (ht : 15/16 < R e f ^ 2) (t : V) (hd : (star g t).card + z t = 4)
      (he : e ∈ star g t) :
      u e < (if f ∈ star g t then u f else 0) + w t / 2 := by
    obtain ⟨z,hz,hval⟩ := hvec t
    have ht' := strong_coordinate hs hr ht z hz (star g t) (by omega) (hw t) (by
      intro k
      rw [hval]
      split
      · exact hmax _ _ ‹_›
      · exact le_rfl)
    rwa [hval,if_pos he,hval] at ht'
  have h := bound hp v h4 hi
  have hj : j ∈ star g v := by
    by_contra ht
    rw [if_neg ht,hu] at h
    linarith [hw v]
  rw [if_pos hj,hu] at h
  obtain ⟨a,ha,hia⟩ := other_endpoint hl v i
  obtain ⟨b,hb,hjb⟩ := other_endpoint hl v j
  have h4a := hsz i hi a hia
  have h4b := hsz j hj b hjb
  have hja := unique_incidence (hx v a ha h4 h4a) hi hia hj hne
  have hib := unique_incidence (hx v b hb h4 h4b) hj hjb hi hne.symm
  have hs' : R j i = R i j := congrArg (fun a : Matrix E E ℝ => a i j) hs
  have ha' := bound hp a h4a hia
  have hb' := bound (e := j) (f := i) (by rwa [hs']) b h4b hjb
  rw [if_neg hja,hu] at ha'
  rw [if_neg hib] at hb'
  exact ⟨a,b,fun hab => hja (hab.symm ▸ hjb),hia,hj,hjb,
    by linarith [hw a],by linarith⟩

private theorem large_stars (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hmin : ∀ v, 4 ≤ (star g v).card + z v) :
    (∑ v ∈ univ.filter (fun v => (star g v).card + z v ≠ 4), ((star g v).card : ℝ)) ≤
      10 * ((Fintype.card E : ℝ) - 2 * Fintype.card V) + 5 * ∑ v, (z v : ℝ) := by
  rw [sum_filter]
  have h := sum_le_sum (s := univ) (fun v _ =>
    show (if (star g v).card + z v ≠ 4 then ((star g v).card : ℝ) else 0) ≤
      5 * ((star g v).card : ℝ) + 5 * (z v : ℝ) - 20 by
      rw [le_sub_iff_add_le]
      have := hmin v
      split
      · exact_mod_cast (show (star g v).card + 20 ≤ 5 * (star g v).card + 5 * z v by omega)
      · exact_mod_cast (show 0 + 20 ≤ 5 * (star g v).card + 5 * z v by omega))
  have ht : (∑ v, ((star g v).card : ℝ)) = 2 * Fintype.card E := by
    exact_mod_cast incidence_total hl
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,ht,sum_const,card_univ,nsmul_eq_mul] at h
  linarith

private theorem clean_vertices (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hmin : ∀ v, 4 ≤ (star g v).card + z v) (hnp : ∀ v, 0 < (star g v).card)
    (W : Finset E) :
    ∃ G : Finset V, (∀ v ∈ G, (star g v).card + z v = 4) ∧
      (∀ v ∈ G, ∀ e ∈ star g v, e ∉ W ∧ ∀ t, e ∈ star g t → (star g t).card + z t = 4) ∧
      (Fintype.card V : ℝ) - G.card ≤
        2 * W.card + 20 * ((Fintype.card E : ℝ) - 2 * Fintype.card V) + 10 * (∑ v, (z v : ℝ)) ∧
      (∑ v ∈ Gᶜ, ((star g v).card : ℝ)) ≤
        4 * ((Fintype.card V : ℝ) - G.card) +
          2 * ((Fintype.card E : ℝ) - 2 * Fintype.card V) + ∑ v, (z v : ℝ) := by
  let B := univ.filter fun v => (star g v).card + z v ≠ 4
  let D := W ∪ B.biUnion (star g)
  let G := (D.image (fun e => (g e).1) ∪ D.image (fun e => (g e).2))ᶜ
  have hg (v) (hv : v ∈ G) (e) (he : e ∈ star g v) : e ∉ D := by
    intro hd
    have hn := (mem_filter.mp he).2
    refine (mem_compl.mp hv) ?_
    by_cases h : (g e).1 = v
    · exact mem_union_left _ (mem_image.mpr ⟨e,hd,h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e,hd,by simpa [h] using hn⟩)
  have hn (v) (hv : v ∈ G) (e) (he : e ∈ star g v)
      (t) (ht : e ∈ star g t) : (star g t).card + z t = 4 := by
    by_contra ht'
    exact hg v hv e he (mem_union_right _ (mem_biUnion.mpr
      ⟨t,mem_filter.mpr ⟨mem_univ _,ht'⟩,ht⟩))
  have h4 (v) (hv : v ∈ G) : (star g v).card + z v = 4 := by
    obtain ⟨e,he⟩ := card_pos.mp (hnp v)
    exact hn v hv e he v he
  refine ⟨G,h4,fun v hv e he =>
    ⟨fun hw => hg v hv e he (mem_union_left _ hw),hn v hv e he⟩,?_,?_⟩
  · have hD : (D.card : ℝ) ≤ W.card +
        (10 * ((Fintype.card E : ℝ) - 2 * Fintype.card V) + 5 * ∑ v, (z v : ℝ)) := by
      have hh : D.card ≤ W.card + ∑ v ∈ B, (star g v).card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      exact (show (D.card : ℝ) ≤ W.card + ∑ v ∈ B, ((star g v).card : ℝ) by
        exact_mod_cast hh).trans (add_le_add le_rfl (large_stars hl hmin))
    have hc : Gᶜ.card ≤ D.card + D.card := by
      dsimp [G]
      rw [compl_compl]
      exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have hh := card_add_card_compl G
    have hh' : Fintype.card V ≤ G.card + (D.card + D.card) := by omega
    linarith [show (Fintype.card V : ℝ) ≤ G.card + ((D.card : ℝ) + D.card) by
      exact_mod_cast hh']
  · have ht := sum_add_sum_compl G (fun v => (star g v).card)
    rw [incidence_total hl] at ht
    have hh : (∑ v ∈ G, ((star g v).card + z v)) = G.card * 4 := by
      rw [sum_congr rfl h4, sum_const,smul_eq_mul]
    rw [sum_add_distrib] at hh
    have hle := sum_le_sum_of_subset (f := z) (subset_univ G)
    have h' : G.card * 4 + (∑ v ∈ Gᶜ, (star g v).card) ≤ 2 * Fintype.card E + ∑ v, z v :=
      by omega
    have ht' : (G.card : ℝ) * 4 + (∑ v ∈ Gᶜ, ((star g v).card : ℝ)) ≤
        2 * Fintype.card E + ∑ v, (z v : ℝ) := by exact_mod_cast h'
    linarith


theorem vertex_weight_order (hs : Rᵀ = R) (hr : R * R = 1)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hmin : ∀ v, 4 ≤ (star g v).card + z v)
    (hnp : ∀ v, 0 < (star g v).card)
    (hx : ∀ v w, v ≠ w → (star g v).card + z v = 4 → (star g w).card + z w = 4 →
      (star g v ∩ star g w).card ≤ 1)
    (hu : ∀ i, 0 < u i)
    (hvec : ∀ v, ∃ z : E → ℝ, R *ᵥ z = z ∧
      ∀ e, |z e| = if e ∈ star g v then u e else 0) :
    ∃ o : V → ℕ, Function.Injective o ∧ ∃ G : Finset V, (∀ v ∈ G, TwoLater g o v) ∧
      (∀ v ∈ G, (star g v).card + z v = 4) ∧
      (Fintype.card V : ℝ) - G.card ≤
        32 * (∑ i, ∑ j, if i ≠ j then R i j ^ 2 * (1 - R i j ^ 2) else 0) +
        2 * (∑ i, |R i i|) + 20 * ((Fintype.card E : ℝ) - 2 * Fintype.card V) + 10 * (∑ v, (z v : ℝ)) ∧
      (∑ v ∈ Gᶜ, ((star g v).card : ℝ)) ≤
        4 * ((Fintype.card V : ℝ) - G.card) +
          2 * ((Fintype.card E : ℝ) - 2 * Fintype.card V) + ∑ v, (z v : ℝ) := by
  let W := univ.filter fun i => ¬ ∃ j, i ≠ j ∧ 15 / 16 < R i j ^ 2
  obtain ⟨G,h4,hg,hc,hd⟩ := clean_vertices hl hmin hnp W
  choose i hi hmax using fun v => exists_max_image (star g v) u
    (card_pos.mp (hnp v))
  let w (v) := u (i v)
  obtain ⟨o,ho,how⟩ := rank_weights w
  refine ⟨o,ho,G,?_,h4,?_,hd⟩
  · intro v hv
    obtain ⟨j,hne,hp⟩ : ∃ j, i v ≠ j ∧ 15 / 16 < R (i v) j ^ 2 := by
      by_contra hn
      exact (hg v hv (i v) (hi v)).1 (mem_filter.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨a,b,hab,hia,hj,hjb,ha,hb⟩ :=
      two_up hs hr hl hx (w := w) (fun z => hu (i z)) hmax hvec (h4 v hv)
        (fun e he => (hg v hv e he).2) (hi v) rfl hne hp
    rcases lt_or_gt_of_ne (ho.ne hab) with h|h
    · exact ⟨i v,j,a,b,hne,hi v,hia,hj,hjb,how _ _ ha,h⟩
    · exact ⟨j,i v,b,a,hne.symm,hj,hjb,hi v,hia,how _ _ hb,h⟩
  · dsimp [W] at hc
    linarith only [hc,weak_row_count hs hr]

#print axioms vertex_weight_order

end
end RailBridge.Paired

/-!
# A strict gain from two bounds on the same partitions

The fourth moment gives a gain unless most rows have a large entry.
In that case the row weights give a vertex order with many paths to later vertices.
-/

namespace RailBridge.Paired
open Matrix Finset
open scoped Matrix Classical
noncomputable section

variable {U V E I : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {p : I → ℝ} {x : I → E → Bool} {g : E → V × V}

private theorem reflection_spread (hp1 : ∑ i, p i = 1)
    (hpair : ∀ a b, a ≠ b → ∑ i, p i * (shade (x i a) * shade (x i b)) = 0)
    {S : U → Finset E} {A : Finset U} (hS : ∀ v ∈ A, (S v).card = 4)
    (hc : ∀ e, (A.filter fun v => e ∈ S v).card ≤ 2)
    (hd : ∀ i j, i ≠ j → (A.filter fun v => i ∈ S v ∧ j ∈ S v).card ≤ 1)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (∑ t, p t * (shade (x t i) * shade (x t j) * shade (x t k) * shade (x t l))) =
        ∑ v ∈ A, if i ∈ S v ∧ j ∈ S v ∧ k ∈ S v ∧ l ∈ S v then (1 : ℝ) else 0)
    (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1) :
    (∑ i, ∑ j, if i ≠ j then R i j ^ 2 * (1 - R i j ^ 2) else 0) ≤
      (3/4) * (∑ t, p t * ∑ i, ∑ j,
        (∑ k, R i k * R k j * shade (x t k) * (shade (x t j) - shade (x t i))) ^ 2) +
      (75/2) * (∑ i, |R i i|) := by
  have h := sign_fourth (d := fun t i => shade (x t i)) hp1
    (fun _ _ => shade_square _) hpair R hs hr h4
  have ht := sum_le_sum (s := A) fun v hv => star_four_bound R hs hr (S v) (hS v hv)
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at ht
  linarith only [h,ht,star_pair_price hs hr hd,star_diagonal_price hc R]

theorem two_connections [Nonempty V]
    (hc : ∀ l, PathSubtour.Nonconstant l → 4 ≤ boundary g l) :
    Connected g univ ∧ ∃ F : Fin 2 → Finset E, (∀ j, Connected g (F j)) ∧
      ∀ e, (univ.filter fun j => e ∈ F j).card ≤ 1 := by
  have ha := connected_of_four_cuts hc
  refine ⟨ha,?_⟩
  obtain ⟨F,hF,hc'⟩ := shared_connections (S := ∅) (k := 2) (b := 1) ha (by norm_num)
    (by
      intro f _
      by_cases h : 1 < (univ.image f).card
      · have hb := count_crossing_edges hc
          (univ.filter fun e => f (g e).1 ≠ f (g e).2) f (by simp) h
        omega
      · omega)
  exact ⟨F,by simpa using hF,by simpa only [card_filter] using hc'⟩

private theorem combine_gains {y C D T m n g b s γ : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ C)
    (hs : s ≤ 4) (hγ : 2/3 ≤ γ) (hγ' : γ ≤ 1)
    (h1 : y + 1/32 * C ≤ (1/2 + 1/10^11) * (n - 1))
    (h2 : D ≤ (1 + 4*(1/10^11)) * m - 2 * (n - 1))
    (h3 : T ≤ 9/8 * C + 75/2 * D)
    (h4 : n - g ≤ 32 * T + 2 * D + 20 * (m - 2 * n) + 10 * s)
    (h5 : b ≤ 4 * (n - g) + 2 * (m - 2 * n) + s)
    (h6 : y + 2 ≤ (1/2 - γ/32) * n + 49/32 * (n - g) + b/32) :
    y ≤ (1/4 - γ/524288) * m := by
  by_cases hn : 2 * n ≤ m + 2
  · have ht := mul_le_mul_of_nonneg_right hγ' (sub_nonneg.mpr hn)
    linarith only [hm,hc,hs,h1,h2,h3,h4,h5,h6,ht,hγ,hγ',mul_le_mul_of_nonneg_right hγ hm]
  · have ht := mul_le_mul_of_nonneg_right hγ (sub_nonneg.mpr (le_of_not_ge hn))
    linarith only [hm,hc,hs,h1,h2,h3,h4,h5,h6,ht,hγ,hγ',mul_le_mul_of_nonneg_right hγ hm]

/-- A lower bound on the fourth moments and a comparison of two mean squares
permit a change of the sign law. The number z counts edges to the deleted root. -/
theorem strict_trace [Nonempty V] {z : V → ℕ} (hz : ∑ v, z v ≤ 4)
    (htrees : Connected g univ ∧ ∃ F : Fin 2 → Finset E, (∀ j, Connected g (F j)) ∧
      ∀ e, (univ.filter fun j => e ∈ F j).card ≤ 1)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hmin : ∀ v, 4 ≤ (star g v).card + z v)
    (hnp : ∀ v, 0 < (star g v).card)
    (hx : ∀ v w, v ≠ w → (star g v).card + z v = 4 → (star g w).card + z w = 4 →
      (star g v ∩ star g w).card ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hpair : ∀ a b, a ≠ b → ∑ i, p i * (shade (x i a) * shade (x i b)) = 0)
    {q : I → ℝ} (hq1 : ∑ i, q i = 1)
    (hqpair : ∀ a b, a ≠ b → ∑ i, q i * (shade (x i a) * shade (x i b)) = 0)
    {γ : ℝ} (hγ : 2/3 ≤ γ) (hγ' : γ ≤ 1)
    (hsq : ∀ (i j : E) (a : E → ℝ),
      (∑ t, q t * (∑ k, a k * shade (x t k) * (shade (x t j) - shade (x t i)))^2) ≤
        3/2 * (∑ t, p t * (∑ k, a k * shade (x t k) * (shade (x t j) - shade (x t i)))^2))
    (hfour : ∀ a b d e, γ - 1 ≤ ∑ i, p i *
      (shade (x i a) * shade (x i b) * shade (x i d) * shade (x i e)))
    {S : U → Finset E} {A : Finset U} (hS : ∀ v ∈ A, (S v).card = 4)
    (hc : ∀ e, (A.filter fun v => e ∈ S v).card ≤ 2)
    (hd : ∀ i j, i ≠ j → (A.filter fun v => i ∈ S v ∧ j ∈ S v).card ≤ 1)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (∑ t, q t * (shade (x t i) * shade (x t j) * shade (x t k) * shade (x t l))) =
        ∑ v ∈ A, if i ∈ S v ∧ j ∈ S v ∧ k ∈ S v ∧ l ∈ S v then (1 : ℝ) else 0)
    {l : I × Bool → V → V} (he : ∀ i b e, x i e = b → l (i,b) (g e).1 = l (i,b) (g e).2) :
    (∑ k, p k.1 * (((univ.image (l k)).card - 1 : ℕ) : ℝ)) ≤
      (1/4 - γ/524288) * Fintype.card E := by
  obtain ⟨ha,F,hF,hc'⟩ := htrees
  obtain ⟨R,u,hs,hr,hu,hvec,hD,hC⟩ := graph_reflection (s := 1/10^11) ha hF hc'
    (by norm_num) (by norm_num) hp hp1 hpair he
  have hT := reflection_spread hq1 hqpair hS hc hd h4 R hs hr
  obtain ⟨o,ho,G,hG,hG4,hsize,hother⟩ := vertex_weight_order hs hr hl hmin hnp hx hu hvec
  have horder := order_gain o ho hp hp1 hpair (γ := γ) (by linarith) hγ' hfour he G hG
    (fun v h => by have := hG4 v h; omega)
  refine combine_gains (by positivity) (sum_nonneg fun i _ =>
    mul_nonneg (hp i) (by positivity)) (s := ∑ v, (z v : ℝ)) (by exact_mod_cast hz)
    hγ hγ' hC hD (g := G.card) ?_ hsize hother ?_
  · refine hT.trans (add_le_add ?_ le_rfl)
    rw [show (9/8:ℝ) = 3/4 * (3/2) by norm_num, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp only [Finset.mul_sum]
    conv_lhs => rw [sum_comm]; enter [2,i]; rw [sum_comm]
    conv_rhs => rw [sum_comm]; enter [2,i]; rw [sum_comm]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      simpa only [Finset.mul_sum] using hsq i j (fun k => R i k * R k j)
  · refine le_trans (le_of_eq ?_) horder
    have hc1 (k) : ((univ.image (l k)).card - 1 : ℕ) + 1 = (univ.image (l k)).card :=
      Nat.sub_add_cancel (card_pos.mpr (univ_nonempty.image _))
    have hc2 (k) : ((univ.image (l k)).card : ℝ) =
        (((univ.image (l k)).card - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (hc1 k).symm
    simp_rw [hc2,mul_add,mul_one,sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    simp [sum_add_distrib,hp1]
    rw [← Finset.mul_sum,hp1,mul_one]

#print axioms strict_trace

/-- Two or fewer parts need only the second moment. -/
theorem small_trace [Nonempty V] (hn : Fintype.card V ≤ 2)
    (hcut : ∀ l, PathSubtour.Nonconstant l → 4 ≤ boundary g l)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hpair : ∀ a b, a ≠ b → ∑ i, p i * (shade (x i a) * shade (x i b)) = 0)
    {l : I × Bool → V → V} (he : ∀ i b e, x i e = b → l (i,b) (g e).1 = l (i,b) (g e).2) :
    (∑ k, p k.1 * (((univ.image (l k)).card - 1 : ℕ) : ℝ)) ≤
      (1/4 - 1/524288) * Fintype.card E := by
  obtain ⟨ha,F,hF,hc⟩ := two_connections hcut
  have h := trace_rank (f := id) (S := ∅) (b := 1) (c := 0) (F := F) ha
    (Classical.arbitrary V) (by decide) (by simpa using hF) (by simp) hc (by norm_num) hp
    (fun e d h _ _ => by rw [hpair e d h,zero_mul]) (fun _ _ => rfl) he
  rw [hp1,image_id,card_univ] at h
  refine h.trans ?_
  by_cases hv : 1 < Fintype.card V
  · have hu := count_crossing_edges hcut univ id (by simp) (by simpa using hv)
    rw [image_id,card_univ,card_univ] at hu
    have h4 : (4:ℝ) ≤ Fintype.card E :=
      by exact_mod_cast (show 4 ≤ Fintype.card E by omega)
    rw [show Fintype.card V - 1 = 1 by omega]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hv), Nat.cast_zero,mul_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)

end
end RailBridge.Paired
