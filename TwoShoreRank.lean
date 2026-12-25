import ComponentBorders
import MarkedIsolation
import EdgePrices
import FirstTour
import RootCutLevels

/-!
# The two-part rank test after root deletion

For each choice of marks and omitted state, one distribution meets every
two-part test with allowance one sixth per edge of the interior cut.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {r : Fin 4 → E} {o : V} {U : Finset V}

/-- The root contacts on one shore. -/
private def portsOn (g : E → Option V × Option V) (U : Finset V) :=
  border g (U.image some) ∩ star g none

omit [Fintype V] in
private theorem border_with_ports (g : E → Option V × Option V) (o : V) (U : Finset V) :
    border g (U.image some) = border (interior g o) U ∪ portsOn g U ∧
    Disjoint (border (interior g o) U) (star g none) := by
  constructor
  · ext e
    rcases ha : g e with ⟨_|v,_|w⟩ <;> simp [portsOn,border,star,interior,ha]
  · rw [disjoint_left]
    intro e
    rcases ha : g e with ⟨_|v,_|w⟩ <;> simp [border,star,interior,ha]

private theorem port_count (hg : Quartic g) (U : Finset V) :
    (portsOn g U).card + (portsOn g Uᶜ).card = 4 := by
  have hp : portsOn g Uᶜ = star g none \ portsOn g U := by
    ext e
    rcases ha : g e with ⟨_|v,_|w⟩ <;> simp [portsOn,border,star,ha]
  rw [hp,add_comm,card_sdiff_add_card_eq_card (show portsOn g U ⊆ star g none from
    inter_subset_right),hg.degree]

private theorem port_parity (hg : Quartic g) {x : E → Bool} (hx : Parity g x)
    {b : Bool} (h : ∀ e ∈ border (interior g o) U, x e = b) :
    Even ((portsOn g U).filter fun e => x e ≠ b).card := by
  let S := U.image (@some V)
  have hq : (portsOn g U).filter (fun e => x e ≠ b) =
      (color x (!b)).filter (fun e => e ∈ border g S) := by
    ext e
    rw [mem_filter,mem_filter,show S = U.image some from rfl,(border_with_ports g o U).1,
      mem_union]
    by_cases he : e ∈ border (interior g o) U
    · simp [color,h _ he]
    · simp [he,color,Bool.eq_not_iff,and_comm]
  rw [hq,even_iff_two_dvd, ← ZMod.natCast_zmod_eq_zero_iff_dvd,card_filter]
  have ht := even_color hx hg (!b) (fun v => if v ∈ S then 1 else 0)
  rw [Nat.cast_sum,← ht]
  apply sum_congr rfl
  intro e _
  by_cases h1 : (g e).1 ∈ S <;> by_cases h2 : (g e).2 ∈ S <;> simp [border,h1,h2]
  decide
variable [Fintype I] {w : I → ℝ} {x : I → E → Bool} {s : Fin 4}

omit [Fintype V] in
/-- Agreement on two specified contacts requires state zero or one specified split. -/
private theorem port_pair (hr : Ports g r) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, Parity g (x i))
    (ht : ∀ k, (∑ i, if cutState (x i ∘ r) = k then w i else 0) = omitState s k)
    {d e : E} (hd : d ∈ star g none) (he : e ∈ star g none) (hne : d ≠ e) :
    (∑ i, if x i d = x i e then w i else 0) ≤ 2/3 := by
  rw [← hr.2] at hd he
  obtain ⟨a,_,rfl⟩ := mem_image.mp hd
  obtain ⟨b,_,rfl⟩ := mem_image.mp he
  have table : ∀ a b : Fin 4, a ≠ b → ∃ k : Fin 4, ∀ l m n p : Bool,
      let y := ![l,m,n,p]
      Even (∑ j, (y j).toNat) → y a = y b → cutState y = 0 ∨ cutState y = k := by
    unfold cutState
    decide
  obtain ⟨k,hk⟩ := table a b (fun h => hne (congrArg r h))
  have pair (i : I) (h : x i (r a) = x i (r b)) :
      cutState (x i ∘ r) = 0 ∨ cutState (x i ∘ r) = k := by
    let y := x i ∘ r
    have hy : ![y 0,y 1,y 2,y 3] = y := by funext j; fin_cases j <;> rfl
    have ha := hk (y 0) (y 1) (y 2) (y 3)
    rw [hy] at ha
    exact ha (hr.even (hx i)) h
  have hu : omitState s 0 + omitState s k ≤ 2/3 := by unfold omitState; split_ifs <;> norm_num
  refine le_trans ?_ hu
  rw [← ht,← ht,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : x i (r a) = x i (r b)
  · rcases pair i h with hz|hz <;> rw [if_pos h] <;> simp only [hz,if_true] <;>
      split_ifs <;> linarith [hw i]
  rw [if_neg h]
  split_ifs <;> linarith [hw i]

/-- Probability of a single color on a cut. -/
def monoMass (w : I → ℝ) (x : I → E → Bool) (Q : Finset E) : ℝ :=
  ∑ i, if ∃ b, ∀ e ∈ Q, x i e = b then w i else 0

theorem monoMass.le {Q : Finset E} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    monoMass w x Q ≤ 1 := by
  refine le_trans (b := ∑ i, w i) (sum_le_sum fun i _ => ?_) ht.le
  split <;> first | rfl | exact hw i

theorem monoMass.sep_le {Q : Finset E} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    {d e : E} (hs : ∀ i b, (∀ k ∈ Q, x i k = b) → x i d = x i e) :
    monoMass w x Q + sep w x d e ≤ 1 := by
  unfold monoMass sep rate
  rw [← sum_add_distrib,← ht]
  apply sum_le_sum
  intro i _
  split
  next h =>
    obtain ⟨b,h⟩ := h
    simp [diff,hs i b h]
  simp only [diff,zero_add]
  split <;> simp [hw i]
private theorem ports_forced (hg : Quartic g) {y : E → Bool} (hy : Parity g y)
    {b : Bool} (h : ∀ e ∈ border (interior g o) U, y e = b)
    (hp : (portsOn g U).card ≤ 1) : ∀ e ∈ border g (U.image some), y e = b := by
  intro e he
  rw [(border_with_ports g o U).1] at he
  rcases mem_union.mp he with he|he
  · exact h e he
  by_contra hn
  have h₁ : 0 < ((portsOn g U).filter fun a => y a ≠ b).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hn⟩⟩
  have h₂ := (card_filter_le (portsOn g U) (fun a => y a ≠ b)).trans hp
  obtain ⟨k,hk⟩ := port_parity hg hy h
  omega

omit [Fintype V] in
private theorem singleton_ports (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    (v : V) : border g (({v} : Finset V).image some) = star g (some v) ∧
      (portsOn g {v}).card ≤ 1 := by
  have eq : border g (({v} : Finset V).image some) = star g (some v) := by
    ext e
    simp [star,border]
  refine ⟨eq,?_⟩
  rw [portsOn,eq]
  exact hs _ _ (by simp)

/-- Parity at a singleton extends the interior color to its root edge. -/
theorem singleton_forced (hg : Quartic g)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    {y : E → Bool} (hy : Parity g y) {v : V} {b : Bool}
    (h : ∀ e ∈ border (interior g o) {v}, y e = b) :
    ∀ e ∈ star g (some v), y e = b := by
  obtain ⟨he,hp⟩ := singleton_ports hs v
  rw [← he]
  exact ports_forced hg hy h hp

omit [Fintype V] in
private theorem port_sum (g : E → Option V × Option V) (o : V) (U : Finset V) :
    (border g (U.image some)).card =
      (border (interior g o) U).card + (portsOn g U).card := by
  rw [(border_with_ports g o U).1,card_union_of_disjoint
    ((border_with_ports g o U).2.mono_right
      (show portsOn g U ⊆ star g none from inter_subset_right))]

/-- In the original graph, the boundaries of the free components use each
paid edge at most twice and each root edge at most once. -/
theorem interior_partition_boundary (hg : Quartic g) (o : V) (P : Finset E) :
    (∑ A ∈ (clusters (interior g o) (univ \ P) univ).parts,
      (border g (A.image some)).card) ≤ 2 * P.card + 4 := by
  let Q := clusters (interior g o) (univ \ P) univ
  have hd : (Q.parts : Set (Finset V)).PairwiseDisjoint (portsOn g) := by
    intro A hA B hB hne
    have hn := disjoint_left.mp (Q.disjoint hA hB hne)
    apply disjoint_left.mpr
    intro e he hf
    rcases h : g e with ⟨_|v,_|w⟩ <;> simp [portsOn,border,h,star] at he hf
    · exact hn he hf
    · exact hn he hf
  have hports : (∑ A ∈ Q.parts, (portsOn g A).card) ≤ 4 := by
    rw [← card_biUnion hd,← hg.degree none]
    apply card_le_card
    intro e he
    obtain ⟨A,_,hA⟩ := mem_biUnion.mp he
    exact (mem_inter.mp hA).2
  simp_rw [port_sum g o]
  rw [sum_add_distrib]
  exact Nat.add_le_add (border_sum_le P) hports

#print axioms interior_partition_boundary

omit [DecidableEq E] in
theorem large_shore (hc : SixCuts g) (hU : U.Nonempty) (hv : Uᶜ.Nonempty)
    (h1 : U.card ≠ 1) : 6 ≤ (border g (U.image some)).card := by
  rw [card_border_eq_boundary]
  apply hc
  · rw [card_image_of_injective _ (Option.some_injective V)]
    have := card_pos.mpr hU
    omega
  obtain ⟨v,hv⟩ := hv
  exact one_lt_card.mpr ⟨none,by simp,some v,by simpa using hv,by simp⟩

/-- After root deletion each cut between two nonempty sides has three or more edges. -/
theorem interior_three (hg : Quartic g) (hc : SixCuts g)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    (o : V) (U : Finset V) (hu : U.Nonempty) (hv : Uᶜ.Nonempty) :
    3 ≤ (border (interior g o) U).card := by
  have h (T : Finset V) (ht : T.Nonempty) (ht' : Tᶜ.Nonempty)
      (hp : (portsOn g T).card ≤ 2) : 3 ≤ (border (interior g o) T).card := by
    by_cases h1 : T.card = 1
    · obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      obtain ⟨eq,hle⟩ := singleton_ports hs v
      have he := port_sum g o {v}
      rw [eq,hg.degree] at he
      omega
    have h₆ := large_shore hc ht ht' h1
    rw [port_sum g o] at h₆
    omega
  by_cases ha : (portsOn g U).card ≤ 2
  · exact h U hu hv ha
  have := port_count hg U
  simpa only [border_compl] using h Uᶜ hv (by simpa using hu) (by omega)

/-- A cut of three interior edges isolates a vertex.
Otherwise both shores have at least six edges before root deletion. -/
theorem interior_singleton (hg : Quartic g) (hc : SixCuts g)
    (hu : U.Nonempty) (hv : Uᶜ.Nonempty)
    (h : (border (interior g o) U).card ≤ 3) :
    ∃ v, border (interior g o) U = border (interior g o) {v} := by
  by_cases hl : U.card = 1
  · obtain ⟨v,rfl⟩ := card_eq_one.mp hl
    exact ⟨v,rfl⟩
  by_cases hr : Uᶜ.card = 1
  · obtain ⟨v,he⟩ := card_eq_one.mp hr
    exact ⟨v,by rw [← he,border_compl]⟩
  have ha := large_shore hc hu hv hl
  have hb := large_shore hc hv (by simpa using hu) hr
  rw [port_sum g o] at ha
  rw [port_sum g o,border_compl] at hb
  have := port_count hg U
  omega

#print axioms interior_three

private theorem mono_one_side (hg : Quartic g) (hc : SixCuts g) (hr : Ports g r)
    (hsingle : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hx : ∀ i, Parity g (x i))
    (hs : ∀ v, ∃ d ∈ star g (some v), ∃ e ∈ star g (some v), 2/3 ≤ sep w x d e)
    (hts : ∀ k, (∑ i, if cutState (x i ∘ r) = k then w i else 0) = omitState s k)
    (hsep : ∀ e ∉ star g none, ∀ j, 1/6 ≤ sep w x e (r j))
    (hU : U.Nonempty) (hv : Uᶜ.Nonempty) (hsmall : (portsOn g U).card ≤ 2)
    (o : V) : monoMass w x (border (interior g o) U) ≤
      (border (interior g o) U).card / (6:ℝ) := by
  let Q := border (interior g o) U
  have hd := (border_with_ports g o U).2
  have hcard : (border g (U.image some)).card = Q.card + (portsOn g U).card := port_sum g o U
  change monoMass w x Q ≤ Q.card / (6:ℝ)
  by_cases hq : 6 ≤ Q.card
  · have h6 : (6:ℝ) ≤ Q.card := by exact_mod_cast hq
    exact (monoMass.le hw ht).trans (by linarith)
  by_cases h1 : U.card = 1
  · obtain ⟨v,rfl⟩ := card_eq_one.mp h1
    obtain ⟨eq,_⟩ := singleton_ports hsingle v
    rw [eq,hg.degree] at hcard
    obtain ⟨d,hd',e,he,hprob⟩ := hs v
    have hb : monoMass w x Q + sep w x d e ≤ 1 := by
      refine monoMass.sep_le hw ht fun i b h => ?_
      have hf := singleton_forced hg hsingle (hx i) h
      exact (hf d hd').trans (hf e he).symm
    have h3 : (3:ℝ) ≤ Q.card := by exact_mod_cast (show 3 ≤ Q.card by omega)
    linarith
  have six : 6 ≤ Q.card + (portsOn g U).card := hcard ▸ large_shore hc hU hv h1
  by_cases h2 : (portsOn g U).card = 2
  · obtain ⟨d,e,hne,heq⟩ := card_eq_two.mp h2
    have hsub : ({d,e} : Finset E) ⊆ star g none := heq ▸
      (show portsOn g U ⊆ star g none from inter_subset_right)
    have hb := port_pair hr hw hx hts (hsub (by simp : d ∈ _)) (hsub (by simp : e ∈ _)) hne
    have he : monoMass w x Q ≤ 2/3 := by
      refine le_trans (sum_le_sum fun i _ => ?_) hb
      split
      next h =>
        obtain ⟨b,hb⟩ := h
        have hv := port_parity hg (hx i) hb
        rw [heq] at hv
        have he : x i d = x i e := by
          by_contra hdiff
          cases b <;> cases ha : x i d <;> cases hc : x i e <;>
            simp [filter_insert,filter_singleton,ha,hc] at hdiff hv
        rw [if_pos he]
      split <;> simp [hw i]
    have h4 : (4:ℝ) ≤ Q.card := by exact_mod_cast (show 4 ≤ Q.card by omega)
    linarith
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨d,hd'⟩ := card_pos.mp (show 0 < (portsOn g U).card by omega)
  have hp : d ∈ star g none := (mem_inter.mp hd').2
  rw [← hr.2] at hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  have hprob := hsep e (disjoint_left.mp hd he) j
  have hb : monoMass w x Q + sep w x e (r j) ≤ 1 := by
    refine monoMass.sep_le hw ht fun i b h => ?_
    exact (h e he).trans (ports_forced hg (hx i) h (by omega) _ (mem_inter.mp hd').1).symm
  have h5 : (5:ℝ) ≤ Q.card := by exact_mod_cast (show 5 ≤ Q.card by omega)
  linarith
/-- One distribution pays for every cut after root deletion.
The budget uses the number of edges across the cut. -/
theorem two_part_response (hg : Quartic g) (hl : ∀ b, (g b).1 ≠ (g b).2)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1) (hc : SixCuts g)
    {A B : V → E} (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (hr : Ports g r) (s : Fin 4) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (x : I → E → Bool),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Parity g (x i)) ∧
      (∀ v, sep w x (A v) (B v) = 2/3) ∧
      (∀ v, ∀ d ∈ star g (some v), ∀ f ∈ star g (some v), sep w x d f ≤ 2/3) ∧
      (∀ k, (∑ i, if cutState (x i ∘ r) = k then w i else 0) = omitState s k) ∧
      (∀ e ∉ star g none, ∀ j, 1/6 ≤ sep w x e (r j)) ∧
      (∑ v, ∑ i, if ∀ e ∈ star g (some v), x i e = x i (A v) then w i else 0) ≤
        2 * (Fintype.card V + 1 : ℝ) / 9 ∧
      ∀ (o : V) (U : Finset V), U.Nonempty → Uᶜ.Nonempty →
        monoMass w x (border (interior g o) U) ≤ (border (interior g o) U).card / (6:ℝ) := by
  obtain ⟨I,hI,w,x,_,hw,ht,hx,hm,hp,hr',hsep,_,_,hmono⟩ := local_response hg hl hs hc h hr s
  refine ⟨I,hI,w,x,hw,ht,hx,hm,hp,hr',hsep,hmono,fun o U hu hv => ?_⟩
  have hd := fun (T : Finset V) =>
    mono_one_side hg hc hr hs hw ht hx
      (fun v => ⟨A v,(h v).1,B v,(h v).2.1,(hm v).ge⟩) hr' hsep (U := T)
  by_cases ha : (portsOn g U).card ≤ 2
  · exact hd U hu hv ha o
  have := port_count hg U
  simpa only [border_compl] using hd Uᶜ hv (by simpa using hu) (by omega) o

#print axioms two_part_response

end
end RailBridge.Paired
