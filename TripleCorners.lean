import ReserveOmission

/-!
# From separate triples to the three boundary laws

Flip each of the first two pairs independently. The third pair
has their sum modulo two as its flip. Uniform choice among the
three rows now gives the required boundary law.
-/

namespace CutParityLaw.Six

open Finset RailBridge PathPair
noncomputable section

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}

private def flip (i : Fin 3) (z : Bool × Bool) : Bool :=
  if i = 0 then z.1 else if i = 1 then z.2 else z.1 ^^ z.2

private theorem flips (i : Fin 3) (c : Bool → ℝ) :
    (∑ z, c (flip i z)) = 2 * ∑ t, c t := by
  fin_cases i <;> simp +decide [Fintype.sum_prod_type,Fintype.sum_bool,flip] <;> ring

/-- The same exact internal counts hold for three different boundary laws. -/
theorem triple_corners (hA : TripleRows g a 1 0)
    (hB : ∀ k : Fin 4, k < 2 → TripleRows g a 0 k) (k : Fin 3) :
    ∃ (r : Fin 3 × Bool × Bool → Pattern) (W : Fin 3 × Bool × Bool → E → ℕ),
      Projects (fun _ => 1/12) r (corner k) ∧
      (∀ x, Fills g a (r x) (W x)) ∧ ∀ z e, (∑ i, W (i,z) e) = 2 := by
  let p : Pattern := (if k = 1 then 1 else 0,false)
  let q : Pattern := (if k = 2 then 0 else 1,false)
  let f (s : Bool) := parity (q.1,s)
  have hp : p.1 < 3 := by unfold p; fin_cases k <;> decide
  have hq : q.1 < 3 := by unfold q; fin_cases k <;> decide
  have ha : p.1 < 2 := by unfold p; fin_cases k <;> decide
  have hh (s : Bool) : (∑ j, bit (f s j)) = 0 := by
    exact (show ∀ r : Pattern, (∑ j, bit (parity r j)) = 0 by
      simp only [Fin.sum_univ_four]; decide) _
  have hh' (z : Bool × Bool) : FillsThree g a (layout p (f z.2) z.1) := by
    by_cases ht : turn p (f z.2) = 1
    · exact hA p hp _ (hh _) ht (fun h => (h rfl).elim) _
    exact hB p.1 ha p hp _ (hh _) ((show ∀ t : ZMod 2, t ≠ 1 → t = 0 by decide) _ ht)
      (fun _ => rfl) _
  choose r W hr hs he using hh'
  refine ⟨fun x => r x.2 x.1,fun x => W x.2 x.1,?_,fun x => he _ _,hs⟩
  have hid (z : Bool × Bool) (i : Fin 3) : r z i = combine p q (i,flip i z) := by
    apply (show ∀ a b : Pattern, (∀ j, parity a j = parity b j) → a = b by decide)
    intro j
    rw [hr,parity_combine p q hp hq]
    have hf : f z.2 j = (parity q j ^^ z.2 : Bool) := by simp [f,q,parity,stateBit]
    unfold layout
    rw [hf]
    exact (show ∀ a b (z : Bool × Bool) i, mask a (b ^^ z.2) (triple z.1 i) =
      combineBit a b (i,flip i z) by decide) _ _ _ _
  have hc := combine_projects p q hp hq (fun _ => by omega)
  have hcorner : combineCorner p q = k := by unfold p q; fin_cases k <;> decide
  rw [hcorner] at hc
  intro d b
  rw [← hc d b,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [hid]
  rw [flips i (fun s => if combine p q (i,s) = (d,b) then (1/12 : ℝ) else 0),mul_sum]
  exact sum_congr rfl fun _ _ => by split <;> norm_num

/-- All triangles and the two indicated aligned divisions suffice at any depth. -/
theorem shore_of_triples (hA : TripleRows g a 1 0)
    (hB : ∀ k : Fin 4, k < 2 → TripleRows g a 0 k) : Shore g a := by
  intro c _
  apply select_by_parent (Fills g a) (price c)
  intro k
  obtain ⟨r,W,hr,he,hs⟩ := triple_corners hA hB k
  refine ⟨_,_,fun _ => 1/12,r,W,fun _ => by norm_num,hr,he,le_of_eq ?_⟩
  have hw (e) : ∑ x, W x e = 8 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [hs]
  simp only [price,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [← mul_sum,← Nat.cast_sum,hw]
  ring

/-- Two divisions of the four pins suffice. Each of their pairs can
have its own first walk. -/
theorem shore_of_pairs (h : ∀ k : Fin 4, k < 2 → ∀ s : Bool, Starts g a (k,s)) : Shore g a :=
  shore_of_triples (triple_of_both (by decide : (0 : Fin 4) < 3) (h 0 (by decide)) 1)
    (fun k hk => triple_of_both (by omega) (h k hk) 0)

/-- Prescribe each of four pairs separately. The paths can share edges. -/
theorem shore_of_paths [Fintype V] [DecidableEq V] [DecidableEq E]
    (hr : RegularShore g a)
    (h : ∀ k : Fin 4, k < 2 → ∀ s : Bool, ∃ L : Finset E,
      Fills g a (k,s) (fun e => (decide (e ∈ L)).toNat) ∧ LeavesTwo g a L (k,s) 6) :
    Shore g a := by
  apply shore_of_pairs
  intro k hk s
  obtain ⟨L,hL,hc⟩ := h k hk s
  exact hc.starts hr (show k < 3 by omega) hL

#print axioms triple_corners
#print axioms shore_of_triples
#print axioms shore_of_paths

end
end CutParityLaw.Six
