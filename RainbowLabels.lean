import IncidenceFlow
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

/-!
# The label test on the parity correction

The intersection of a mixed component with the overlap is a flow.
Its values off a spanning tree give the values on the tree.
The test also uses the even cuts of the incidence graph on the overlap.
-/

namespace RailBridge.Binary
open Finset Paired
noncomputable section

variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {z : V → ZMod 2}

/-- A constant sum on the overlap forces the two first labels to be constant. -/
theorem fixed_from_incidence [Fintype V] [DecidableEq V]
    (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    {u w : V → ZMod 2} (hu : OnParts g x 0 u) (hw : OnParts g x 1 w)
    {d : ZMod 2} (he : ∀ v, z v = 1 → u v + w v = d) :
    (∀ i j, u i = u j) ∧ (∀ i j, w i = w j) := by
  have hw' : OnParts g x 1 (fun v => d - w v) := by
    intro e h
    exact sub_eq_zero.mpr (congrArg (d - ·) (sub_eq_zero.mp (hw e h)))
  obtain ⟨f,hf⟩ := incidence_labels hu hw'
  have hh (i j) : f i = f j := by
    have hb : ∀ a b : ZMod 2, decide (a = 0) = decide (b = 0) → a = b := by decide
    refine hb _ _ (hc (fun a => decide (f a = 0)) ?_ i j)
    intro v hv
    dsimp only
    rw [(hf v).1,(hf v).2,eq_sub_of_add_eq (he v (mem_filter.mp hv).2)]
  constructor
  · intro i j
    rw [← (hf i).1,← (hf j).1]
    exact hh _ _
  · intro i j
    have heq := hh (incidence g x i).2 (incidence g x j).2
    rw [(hf i).2,(hf j).2] at heq
    exact sub_right_inj.mp heq

/-- Two different rows specify one pair of bits. -/
private theorem two_coordinates (i j : Fin 3) (h : i ≠ j) (a b : ZMod 2) :
    ∃ c d : ZMod 2, ![c, d, c + d] i = a ∧ ![c, d, c + d] j = b := by
  revert i j
  exact (by decide : ∀ (a b : ZMod 2) (i j : Fin 3), i ≠ j →
    ∃ c d : ZMod 2, ![c, d, c + d] i = a ∧ ![c, d, c + d] j = b) a b

/-- Each of the four bit pairs has the same set of odd vertices. -/
theorem RealizesMarks.symbol_sum [Fintype V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    (c d : ZMod 2) (f : V → ZMod 2)
    (hf : ∀ e, x e = c → y e = d → diff g f e = 0) :
    ∑ v, z v * f v = 0 := by
  rw [← hr c f]
  calc
    _ = (1 + d) * ∑ e, if x e = c then diff g f e else 0 := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases hxe : x e = c
      · rw [if_pos hxe,if_pos hxe]
        by_cases hye : y e = d
        · rw [hf e hxe hye,mul_zero,mul_zero]
        · rw [(show ∀ r s : ZMod 2, r ≠ s → r = 1+s by decide) (y e) d hye]
      · simp [hxe]
    _ = 0 := by rw [hx.color_zero he, mul_zero]

/-- Labels on distinct rows are orthogonal on the overlap. -/
theorem RealizesMarks.rows_orthogonal [Fintype V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {i j : Fin 3} (hij : i ≠ j) {a b : ZMod 2} {u w : V → ZMod 2}
    (hu : OnParts g (triple x y i) a u) (hw : OnParts g (triple x y j) b w) :
    ∑ v, z v * (u v * w v) = 0 := by
  obtain ⟨c,d,hi,hj⟩ := two_coordinates i j hij a b
  let f := fun v => u v * w v
  have hf (e : E) (hxe : x e = c) (hye : y e = d) : diff g f e = 0 := by
    have h (k : Fin 3) : triple x y k e = ![c,d,c+d] k := by
      fin_cases k <;> simp [triple,hxe,hye]
    have h1 := sub_eq_zero.mp (hu e ((h i).trans hi))
    have h2 := sub_eq_zero.mp (hw e ((h j).trans hj))
    simp [diff,f,h1,h2]
  exact hr.symbol_sum hx he c d f hf

/-- Each component has an even number of marks. -/
theorem RealizesMarks.row_sum [Fintype V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {i : Fin 3} {a : ZMod 2} {u : V → ZMod 2}
    (hu : OnParts g (triple x y i) a u) :
    ∑ v, z v * u v = 0 := by
  obtain ⟨j,hij⟩ := exists_ne i
  simpa using hr.rows_orthogonal hx he hij.symm hu
    (show OnParts g (triple x y j) 0 (fun _ => 1) from fun e _ => by simp [diff])

/-- A dependence can use only labels with even intersections in the opposite class. -/
theorem RealizesMarks.opposite_zero [Fintype V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {s : V} (hs : z s = 1)
    {L : Fin 3 × Bool → V → ZMod 2}
    (hL : ∀ i c, OnParts g (triple x y i) (if c then 1 else 0) (L (i,c)))
    (ht : ∀ u v, z u = 1 → z v = 1 → (∑ j, L j u) = ∑ j, L j v)
    (i : Fin 3) (c : Bool) (w : V → ZMod 2)
    (hw : OnParts g (triple x y i) (if c then 0 else 1) w) :
    ∑ v, z v * (L (i,c) v * w v) = 0 := by
  have hall : ∑ j, ∑ v, z v * (L j v * w v) = 0 := by
    rw [sum_comm]
    calc
      _ = (∑ j, L j s) * ∑ v, z v * w v := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro v _
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        rcases (show ∀ p : ZMod 2, p = 0 ∨ p = 1 by decide) (z v) with h|h
        · simp [h]
        rw [ht v s h hs]
        ring
      _ = 0 := by rw [hr.row_sum hx he hw,mul_zero]
  rw [sum_eq_single (i,c)] at hall
  · exact hall
  · rintro ⟨j,d⟩ _ h
    by_cases hij : j = i
    · subst j
      have hd : (if d then 1 else 0 : ZMod 2) = if c then 0 else 1 := by
        cases d <;> cases c <;> simp_all
      have hpart := hL i d
      rw [hd] at hpart
      refine hr.row_sum hx he (i := i) (a := if c then 0 else 1)
        (u := fun v => L (i,d) v * w v) ?_
      intro e heq
      simp [diff, sub_eq_zero.mp (hpart e heq), sub_eq_zero.mp (hw e heq)]
    exact hr.rows_orthogonal hx he hij (hL j d) hw
  · simp

/-- A mixed label gives a flow on the incidence graph after restriction to the overlap. -/
theorem RealizesMarks.mixed_flow [Fintype V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {i : Fin 3} (hi : i ≠ 0) {a : ZMod 2} {u : V → ZMod 2}
    (hu : OnParts g (triple x y i) a u) :
    Flow (incidence g x) (fun v => z v * u v) := by
  apply incidence_flow_iff.mpr
  intro b w hw
  simpa only [mul_assoc] using hr.rows_orthogonal hx he hi hu
    (show OnParts g (triple x y 0) b w from hw)

/-- Each mixed label that is constant off the tree is constant on the full overlap. -/
theorem RealizesMarks.mixed_from_tree [Fintype V] [DecidableEq V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {i : Fin 3} (hi : i ≠ 0) {a : ZMod 2} {u : V → ZMod 2}
    (hu : OnParts g (triple x y i) a u)
    {T : Finset V} (hc : Connected (incidence g x) T)
    (hm : ∀ v ∈ T, ¬Connected (incidence g x) (T.erase v))
    {d : ZMod 2} (hd : ∀ v ∉ T, z v = 1 → u v = d) :
    ∀ v, z v = 1 → u v = d := by
  have hu' : OnParts g (triple x y i) a (fun v => u v - d) := by
    intro e h
    simp [diff,sub_eq_zero.mp (hu e h)]
  have hf := hr.mixed_flow hx he hi hu'
  have hzero (v) (hv : v ∉ T) : z v * (u v - d) = 0 := by
    rcases (show ∀ p : ZMod 2, p = 0 ∨ p = 1 by decide) (z v) with h|h
    · simp [h]
    simp [hd v hv h]
  intro v hv
  exact sub_eq_zero.mp (by simpa [hv] using hf.tree_zero hc hm hzero v)

/-- One flat label for each of the six classes. -/
private theorem class_on_parts [Fintype E]
    {L : Fin 3 × Bool → V → ZMod 2}
    (hL : ∀ j : Fin 3 × Bool, ∀ e ∈ color (fun e => decide (triple x y j.1 e = 1)) j.2,
      L j (g e).1 = L j (g e).2)
    (i : Fin 3) (c : Bool) :
    OnParts g (triple x y i) (if c then 1 else 0) (L (i,c)) := by
  intro e he
  refine sub_eq_zero.mpr (hL (i,c) e (mem_filter.mpr ⟨mem_univ _,?_⟩))
  change decide (triple x y i e = 1) = c
  rw [he]
  cases c <;> decide

private theorem labels_of_mixed [Fintype V] [DecidableEq V]
    {s : V} (hs : z s = 1)
    (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    {L : Fin 3 × Bool → V → ZMod 2}
    (hp : ∀ i c, OnParts g (triple x y i) (if c then 1 else 0) (L (i,c)))
    (ht : ∀ u v, z u = 1 → z v = 1 → (∑ j, L j u) = ∑ j, L j v)
    (hm : ∀ i : Fin 3, i ≠ 0 → ∀ c v, z v = 1 → L (i,c) v = L (i,c) s) :
    ∀ j u v, z u = 1 → z v = 1 → L j u = L j v := by
  have hfixed (v : V) (hv : z v = 1) :
      L (0,false) v + L (0,true) v = L (0,false) s + L (0,true) s := by
    have eq := ht v s hv hs
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
      hm 1 (by decide) true v hv, hm 1 (by decide) false v hv,
      hm 2 (by decide) true v hv, hm 2 (by decide) false v hv] at eq
    linear_combination eq
  obtain ⟨h0,h1⟩ := fixed_from_incidence hc (u := L (0,false)) (w := L (0,true))
    (hp 0 false) (hp 0 true) hfixed
  rintro ⟨i,c⟩ v w hv hw
  by_cases hi : i = 0
  · subst i
    cases c
    · exact h0 v w
    · exact h1 v w
  exact (hm i hi c v hv).trans (hm i hi c w hw).symm

/-- It suffices to detect each nonconstant mixed label with an opposite component.
The test uses only the marked vertices. -/
theorem RealizesMarks.rainbow_of_intersections [Fintype V] [DecidableEq V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {s : V} (hs : z s = 1)
    (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    (hd : ∀ i : Fin 3, i ≠ 0 → ∀ (a : ZMod 2) u, OnParts g (triple x y i) a u →
      (∀ w, OnParts g (triple x y i) (1+a) w → ∑ v, z v * (u v * w v) = 0) →
      ∀ v, z v = 1 → u v = u s) :
    RainbowTest g (fun i e => decide (triple x y i e = 1)) z := by
  intro L hL ht
  have hp := class_on_parts hL
  have hm (i : Fin 3) (hi : i ≠ 0) (c : Bool) (v : V) (hv : z v = 1) :
      L (i,c) v = L (i,c) s := by
    refine hd i hi _ _ (hp i c) ?_ v hv
    intro w hw
    rw [show (1 + if c then 1 else 0 : ZMod 2) = if c then 0 else 1 by cases c <;> decide] at hw
    exact hr.opposite_zero hx he hs hp ht i c w hw
  exact labels_of_mixed hs hc hp ht hm

#print axioms RealizesMarks.rainbow_of_intersections
#print axioms RealizesMarks.rows_orthogonal
#print axioms RealizesMarks.opposite_zero

/-- The mixed labels give a flow on the overlap, also after a constant shift. -/
private theorem RealizesMarks.mixed_total [Fintype V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {L : Fin 3 × Bool → V → ZMod 2}
    (hL : ∀ j : Fin 3 × Bool, ∀ e ∈ color (fun e => decide (triple x y j.1 e = 1)) j.2,
      L j (g e).1 = L j (g e).2)
    (d : ZMod 2) :
    Flow (incidence g x) (fun v =>
      z v * (((∑ j, L j v) - d) - (L (0,true) v + L (0,false) v))) := by
  have hf (i : Fin 3) (hi : i ≠ 0) (c : Bool) :=
    hr.mixed_flow hx he hi (class_on_parts hL i c)
  have hd : Flow (incidence g x) (fun v => z v * (-d)) :=
    hr.mixed_flow hx he (i := 1) (a := 0) (by decide) (fun e _ => by simp [diff])
  have h := (((hf 1 (by decide) true).add (hf 1 (by decide) false)).add
    ((hf 2 (by decide) true).add (hf 2 (by decide) false))).add hd
  convert h using 1
  funext v
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool]
  ring

/-- Only the correction edges need comparisons with the reserved edge.
The first pair of labels must give a cut that is also a flow on the overlap. -/
theorem RealizesMarks.rainbow_iff_correction [Fintype V] [DecidableEq V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {s : V} (hs : z s = 1) {T : Finset V}
    (ht : T ⊆ (univ.filter fun v => z v = 1).erase s)
    (hc : Connected (incidence g x) T)
    (hm : ∀ v ∈ T, ¬Connected (incidence g x) (T.erase v)) :
    RainbowTest g (fun i e => decide (triple x y i e = 1)) z ↔
    ∀ L : Fin 3 × Bool → V → ZMod 2,
      (∀ j : Fin 3 × Bool, ∀ e ∈ color (fun e => decide (triple x y j.1 e = 1)) j.2,
        L j (g e).1 = L j (g e).2) →
      Flow (incidence g x) (fun v => z v * (L (0,true) v + L (0,false) v)) →
      (∀ v ∉ insert s T, z v = 1 → (∑ j, L j v) = ∑ j, L j s) →
      ∀ i : Fin 3, i ≠ 0 → ∀ c, ∀ v ∉ insert s T, z v = 1 → L (i,c) v = L (i,c) s := by
  constructor
  · intro h L hL hf hh
    have hz := (hr.mixed_total hx he hL (∑ j, L j s)).add hf
    have hsum : Flow (incidence g x) (fun v => z v * ((∑ j, L j v) - ∑ j, L j s)) := by
      simpa only [← mul_add,sub_add_cancel] using hz
    have hout (v) (hv : v ∉ T) : z v * ((∑ j, L j v) - ∑ j, L j s) = 0 := by
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (z v) with h0|h1
      · rw [h0,zero_mul]
      by_cases hvs : v = s
      · simp [hvs]
      simp [hh v (by simp [hv,hvs]) h1]
    have hconst (v) (hv : z v = 1) : (∑ j, L j v) = ∑ j, L j s :=
      sub_eq_zero.mp (by simpa [hv] using hsum.tree_zero hc hm hout v)
    exact fun i _ c v _ hv => h L hL
      (fun u w hu hw => (hconst u hu).trans (hconst w hw).symm) (i,c) v s hv hs
  intro h L hL hsum
  have hf : Flow (incidence g x) (fun v => z v * (L (0,true) v + L (0,false) v)) := by
    convert hr.mixed_total hx he hL (∑ j, L j s) using 1
    funext v
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (z v) with h0|h1
    · simp [h0]
    rw [hsum v s h1 hs,sub_self,zero_sub,CharTwo.neg_eq]
  have hoff := h L hL hf (fun v _ hv => hsum v s hv hs)
  have ht' (i : Fin 3) (hi : i ≠ 0) (c : Bool) (v : V) (hv : z v = 1) :
      L (i,c) v = L (i,c) s := by
    refine hr.mixed_from_tree hx he hi (class_on_parts hL i c) hc hm ?_ v hv
    intro w hw hwz
    by_cases hws : w = s
    · rw [hws]
    exact hoff i hi c w (by simp [hws, hw]) hwz
  have hconn := connected_mono hc (ht.trans (erase_subset _ _))
  exact labels_of_mixed hs hconn (class_on_parts hL) hsum ht'

/-- If the overlap size is at most the node count, the four mixed tests are empty. -/
theorem RealizesMarks.rainbow_of_cycle [Fintype V] [DecidableEq V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {s : V} (hs : z s = 1) (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    (hn : (univ.filter fun v => z v = 1).card ≤ Nat.card (CycleNode g x)) :
    RainbowTest g (fun i e => decide (triple x y i e = 1)) z := by
  classical
  letI : Fintype (CycleNode g x) := Fintype.ofFinite _
  have hz : Flow (incidence g x) z := by
    simpa using hr.mixed_flow hx he (i := 1) (a := 0) (u := fun _ => 1)
      (by decide) (fun e _ => by simp [diff])
  obtain ⟨T,ht,hcT,hmT,hcard⟩ := hz.correction_tree hs hc
  apply (hr.rainbow_iff_correction hx he hs ht hcT hmT).mpr
  intro L _ _ _ i _ c v hv hvz
  rw [Nat.card_eq_fintype_card] at hn
  have hmem : v ∈ (univ.filter fun v => z v = 1).erase s \ T :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hv (by simp [h]),
      mem_filter.mpr ⟨mem_univ v,hvz⟩⟩,fun h => hv (mem_insert_of_mem h)⟩
  have hpos : 0 < ((univ.filter fun v => z v = 1).erase s \ T).card := card_pos.mpr ⟨v,hmem⟩
  omega

#print axioms RealizesMarks.rainbow_of_cycle
#print axioms RealizesMarks.rainbow_iff_correction
#print axioms RealizesMarks.mixed_flow
#print axioms RealizesMarks.mixed_from_tree
end
end RailBridge.Binary
