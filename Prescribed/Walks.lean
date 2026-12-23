import Prescribed.Marks
import Prescribed.Rates
import SearchLaw.Tours

/-!
# A spanning walk with two prescribed ends

The single edges S pay twice for each absence. The low edges D save one copy per
three rows. Their number exceeds twice the size of S by one.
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

omit [Fintype V] [DecidableEq V] in
theorem interior_price {B : Finset E} (hd : Disjoint (singles L) D)
    (hs : Disjoint (singles L ∪ D) B) (hr : ∀ i, Disjoint (X i) B)
    (hc : ∀ e ∉ B, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2))
    (w : E → ℝ) : (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ singles L \ X i, w e)) =
      (q : ℝ) * (2 * (∑ e ∈ univ \ B, w e) +
        2 * (∑ e ∈ singles L, w e) - ∑ e ∈ D, w e) := by
  let w' e := if e ∈ univ \ B then w e else 0
  have same (A : Finset E) (ha : Disjoint A B) : (∑ e ∈ A, w' e) = ∑ e ∈ A, w e :=
    sum_congr rfl fun e he => by simp [w',disjoint_left.mp ha he]
  have H := search_price (X := X) hd w'
    (fun e he => hc e (by intro h; simp [w',h] at he))
  obtain ⟨h₁,h₂⟩ := disjoint_union_left.mp hs
  rw [same _ h₁,same _ h₂,show (∑ e, w' e) = ∑ e ∈ univ \ B, w e by
    unfold w'; rw [sum_ite_mem,univ_inter]] at H
  refine Eq.trans ?_ H
  refine sum_congr rfl fun i _ => ?_
  rw [same _ (hr i),same _ (h₁.mono_left sdiff_subset)]

theorem SearchGroups.prescribed_walks (h : SearchGroups g y U L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hu : insert y U = (univ.erase r).erase x)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y)
    (hf : ∀ b ∈ L, b.center = y → b.edges = star g y \ (star g r ∪ star g x))
    (hyu : y ∉ U) (hc : ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P →
      ∃ v ∈ K, ∀ c ∈ L, c.center = v → c.edges.card ≤ 1) :
    ∃ S D : Finset E, Disjoint S D ∧ Disjoint (S ∪ D) (star g r) ∧
      star g x \ star g r ⊆ D ∧ D.card = 2 * S.card + 1 ∧ D.card < Fintype.card V ∧
      ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
        (∀ i, Disjoint (X i) (star g r)) ∧
        (∀ i, ∀ z : V → ZMod 2, (∑ e ∈ X i, (z (g e).1 + z (g e).2)) = z x + z y) ∧
        (∀ i, Joins g (X i ∪ (S \ X i)) (univ.erase r)) ∧
        (∀ w : E → ℝ, (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ S \ X i, w e)) =
          (q : ℝ) * (2 * (∑ e ∈ univ \ star g r, w e) +
            2 * (∑ e ∈ S, w e) - ∑ e ∈ D, w e)) ∧
        ∀ v ≠ r, (∑ i,
          let k := (X i ∩ star g v).card + if v = x ∨ v = y then 1 else 0
          if k = 2 then (0 : ℕ) else if k = 4 then 2 else 3) ≤ 3 * q := by
  obtain ⟨D,hd,hdr,hdx⟩ := h.low_at_terminal hl hu
  obtain ⟨hcnt,hlt⟩ := h.terminal_count hg hl h6 hn hu hyu hx hy hd hdr hdx
  obtain ⟨M,hm,hp,hcross⟩ := h.separator_marks hg hl h6 hn hd hc
  obtain ⟨q,hq,X,hr,he,hh,hb,hs⟩ := h.terminal_rows hg hl h6 hn hu hx hy hxy
    hf hd hdx hm hp hcross
  have hsr : Disjoint (singles L ∪ D) (star g r) := by
    refine disjoint_union_left.mpr ⟨disjoint_left.mpr fun e he => ?_,hdr⟩
    have he' := singles_subset L he
    rw [h.terminal_edges hl hu] at he'
    exact (mem_sdiff.mp (mem_sdiff.mp he').1).2
  refine ⟨singles L,D,hd.disjoint,hsr,hdx,hcnt,hlt,q,hq,X,hr,he,?_,
    interior_price hd.disjoint hsr hr hb,h.terminal_fee_bound hg hl h6 hn hu hx hy hxy hd hm hr he hb hs⟩
  intro i
  refine h.terminal_join hl hu (hr i) ?_ (hh i)
  have hp (z) := (he i z).trans (add_comm (z x) (z y))
  obtain ⟨k,hk⟩ := (terminal_degree hp hxy).mpr rfl
  exact card_pos.mp (by omega)

#print axioms SearchGroups.prescribed_walks

end
end RailBridge.Paired
