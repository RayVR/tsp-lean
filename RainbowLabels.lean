import RainbowReach
import RainbowTest

/-!
# The exact label test on the vertices with two colors in all three rows

The overlap must connect the components of the first two-factor and its complement.
With these connections, the test on the overlap suffices.
-/

namespace RailBridge.Binary
open Paired Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x y : E → ZMod 2} {z : V → ZMod 2}
    {s t : V} {A B : V → E}

private theorem value_bit {a : ZMod 2} {c : Bool} :
    decide (a = 1) = c ↔ a = if c then 1 else 0 := by
  fin_cases a <;> cases c <;> simp

/-- Values on the overlap give all active values.
The sum gives the value of each remaining class. -/
theorem RealizesMarks.independent_rows
    (hr : RealizesMarks g x y z) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v c, ((Paired.star g v).filter fun e => x e = c).card = 2)
    (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    (hs : z s = 1) (hm : ∀ v, A v ∈ Paired.star g v ∧ B v ∈ Paired.star g v)
    (h : LocalTriple g s t A B (fun i e => decide (triple x y i e = 1)))
    (ht : RainbowTest g (fun i e => decide (triple x y i e = 1)) z) :
    IndependentTriple g s t A B (fun i e => decide (triple x y i e = 1)) := by
  refine ⟨h,?_⟩
  intro L hL hsum
  have he (u v) : (∑ i, L i u) = ∑ i, L i v := by
    simpa using hsum () u v
  have ha := ht L hL (fun u v _ _ => he u v)
  refine constant_of_present (g := g) (x := fun i e => decide (triple x y i e = 1))
    (s := s) h.xor_eq
    (fun v => ⟨A v,(hm v).1,B v,(hm v).2,h.mark v⟩) he ?_
  rintro ⟨i,c⟩ v ⟨e,hv,hec⟩
  have hpart : OnParts g (triple x y i) (if c then 1 else 0) (L (i,c)) := by
    intro f hf
    exact sub_eq_zero.mpr (hL (i,c) f (mem_filter.mpr ⟨mem_univ _,value_bit.mpr hf⟩))
  exact hr.reach_rows hl hd hc i hpart (fun w hw => ha (i,c) w s hw hs)
    v ⟨e,hv,value_bit.mp hec⟩

omit [DecidableEq E] in
theorem connected_of_labels {X : Fin 3 → E → Bool}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v c, ((Paired.star g v).filter fun e => x e = c).card = 2)
    (hx : ∀ e, X 0 e = decide (x e = 1))
    (hz : ∀ v, z v = 1 ↔ ∀ i c, ∃ e ∈ Paired.star g v, X i e = c)
    (hs : z s = 1)
    (h : Separates g (fun j : Fin 3 × Bool => color (X j.1) j.2)
      (fun (_ : Unit) _ => (1 : ZMod 2))) :
    Connected (incidence g x) (univ.filter fun v => z v = 1) := by
  intro b hb
  let q (p : Bool) : ZMod 2 := if p then 1 else 0
  let L (j : Fin 3 × Bool) (v : V) : ZMod 2 :=
    if j.1 = 0 then q (b (if j.2 then (incidence g x v).2 else (incidence g x v).1)) else 0
  have hL (j : Fin 3 × Bool) (e) (he : e ∈ color (X j.1) j.2) :
      L j (g e).1 = L j (g e).2 := by
    obtain ⟨i,c⟩ := j
    by_cases hi : i = 0
    · subst i
      have hv : X 0 e = c := (mem_filter.mp he).2
      rw [hx,value_bit] at hv
      cases c
      · exact congrArg q ((incidence_parts b e).1 hv)
      · exact congrArg q ((incidence_parts b e).2 hv)
    · simp [L,hi]
  have hz0 (v) (hv : z v = 1) : (∑ j, L j v) = 0 := by
    have hbe := hb v (mem_filter.mpr ⟨mem_univ _,hv⟩)
    simp [L, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool, hbe,
      CharTwo.add_self_eq_zero]
  have ha := active_of_labels hl hz ⟨s,hs⟩ h L hL
    (fun u v hu hv => (hz0 u hu).trans (hz0 v hv).symm)
  have hact (v) (c : Bool) : ∃ e ∈ Paired.star g v, X 0 e = c := by
    obtain ⟨e,he⟩ := card_pos.mp ((show 0 < 2 by decide).trans_eq (hd v (if c then 1 else 0)).symm)
    exact ⟨e,(mem_filter.mp he).1,(hx e).trans (value_bit.mpr (mem_filter.mp he).2)⟩
  have hs' := hb s (mem_filter.mpr ⟨mem_univ _,hs⟩)
  have hq : Function.Injective q := by intro p r; cases p <;> cases r <;> simp [q]
  have hval (p) : b p = b (incidence g x s).1 := by
    obtain ⟨v,hv|hv⟩ := incidence_cover p
    · rw [hv]
      exact hq (ha (0,false) v s (hact v _) (hact s _))
    · rw [hv,hs']
      exact hq (ha (0,true) v s (hact v _) (hact s _))
  exact fun p r => (hval p).trans (hval r).symm

/-- For a fixed first factor the incidence graph and the test on the overlap
give the exact criterion for the six labels. -/
theorem RealizesMarks.independent_iff
    (hr : RealizesMarks g x y z) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Flow g x) (hd : ∀ v c, ((Paired.star g v).filter fun e => x e = c).card = 2)
    (hm : ∀ v, A v ∈ Paired.star g v ∧ B v ∈ Paired.star g v ∧ x (A v) ≠ x (B v))
    (hs : z s = 1) (ht : z t = 0) :
    IndependentTriple g s t A B (fun i e => decide (triple x y i e = 1)) ↔
      Connected (incidence g x) (univ.filter fun v => z v = 1) ∧
      RainbowTest g (fun i e => decide (triple x y i e = 1)) z := by
  obtain ⟨h,hz⟩ := hr.local_rows (A := A) (B := B) hg hx
    (fun v => Or.inl (hm v).2.2) hs ht
  constructor
  · intro hi
    exact ⟨connected_of_labels hl hd (fun _ => rfl) hz hs hi.labels,
      rainbow_test_of_labels hl hz ⟨s,hs⟩ hi.labels⟩
  · rintro ⟨hc,hrain⟩
    exact hr.independent_rows hl hd hc hs (fun v => ⟨(hm v).1,(hm v).2.1⟩) h hrain

#print axioms RealizesMarks.independent_iff
#print axioms RealizesMarks.independent_rows
#print axioms connected_of_labels
end
end RailBridge.Binary
