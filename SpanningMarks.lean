import IncidenceCuts
import OverlapCuts
import RainbowTrails

/-!
# Local triples with a connected overlap

Select a two-factor and its complement in a bipartite atom.
The incidence graph has a connected even set through one specified vertex
and off a second vertex. This set gives the overlap with a second flow.
-/

namespace RailBridge.Binary
open Finset Paired
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : E → ZMod 2} {s t : V}

/-- Each first factor gives a minimal overlap.
For h incidence nodes, the correction uses at most h - 2 edges.
The label test is a separate condition. -/
theorem spanning_overlap (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V) (hb : ∃ b : V → Bool, ∀ e, b (g e).1 ≠ b (g e).2)
    (hdeg : ∀ v c, ((star g v).filter fun e => x e = c).card = 2)
    (hst : s ≠ t) :
    ∃ (z : V → ZMod 2) (y : E → ZMod 2),
      RealizesMarks g x y z ∧ z s = 1 ∧ z t = 0 ∧
      Connected (incidence g x) (univ.filter fun v => z v = 1) ∧
      (∀ w, Flow (incidence g x) w → w s = 1 → (∀ v, z v = 0 → w v = 0) →
        Connected (incidence g x) (univ.filter fun v => w v = 1) → w = z) ∧
      ∃ T ⊆ (univ.filter fun v => z v = 1).erase s,
        Connected (incidence g x) T ∧
        (∀ v ∈ T, ¬Connected (incidence g x) (T.erase v)) ∧
        ((univ.filter fun v => z v = 1).erase s \ T).card + 2 ≤ Nat.card (CycleNode g x) := by
  classical
  haveI : Fintype (CycleNode g x) := Fintype.ofFinite _
  have hcut := incidence_four (x := x) hg (incidence g x) incidence_cover
    incidence_parts fun _ _ hu hw =>
    hu.disagreement_four hg h6 hn hb hdeg hw
  obtain ⟨z₀,hz₀,hs₀,ht₀,hc₀⟩ := incidence_flow hcut hst
  obtain ⟨z,hz,hs,hsub,hc,hm⟩ := hz₀.minimal_support hs₀ hc₀
  obtain ⟨y,hy⟩ := (incidence_flow_iff.mp hz).realize
  obtain ⟨T,hT,hcT,hmT,hcard⟩ := hz.correction_tree hs hc
  have hne : (incidence g x s).1 ≠ (incidence g x s).2 := by simp [incidence]
  have hsize := hz.card_of_minimal hs hne hc hm
  refine ⟨z,y,hy,hs,hsub t ht₀,hc,hm,T,hT,hcT,hmT,?_⟩
  rw [Nat.card_eq_fintype_card]
  omega

/-- The local conditions and a connected overlap hold for all marks. -/
theorem bipartite_local (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V) (b : V → Bool) (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (hst : s ≠ t) (A B : V → E)
    (hm : ∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) :
    ∃ (x y : E → ZMod 2) (z : V → ZMod 2),
      Flow g x ∧ (∀ v, x (A v) ≠ x (B v)) ∧ (∀ v c, ((star g v).filter fun e => x e = c).card = 2) ∧
      RealizesMarks g x y z ∧ z s = 1 ∧ z t = 0 ∧
      Connected (incidence g x) (univ.filter fun v => z v = 1) ∧
      LocalTriple g s t A B (fun i e => decide (triple x y i e = 1)) := by
  obtain ⟨x,hx,hsep,hdeg⟩ := bipartite_marks hg b hb A B hm
  obtain ⟨z,y,hr,hs,ht,hc,_,_⟩ := spanning_overlap hg h6 hn ⟨b,hb⟩ hdeg hst
  exact ⟨x,y,z,hx,hsep,hdeg,hr,hs,ht,hc,(hr.local_rows hg hx (fun v => Or.inl (hsep v)) hs ht).1⟩

/-- A test with no edge marks suffices. The two-factor rule supplies the first flow. -/
theorem independent_of_factors (hg : Quartic g) (b : V → Bool)
    (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (h : ∀ x : E → ZMod 2, Flow g x →
      (∀ v c, ((star g v).filter fun e => x e = c).card = 2) →
      ∀ s t, s ≠ t → (star g s ∩ star g t).Nonempty →
        ∃ (z : V → ZMod 2) (y : E → ZMod 2),
          RealizesMarks g x y z ∧ z s = 1 ∧ z t = 0 ∧
          Connected (incidence g x) (univ.filter fun v => z v = 1) ∧
          RainbowTest g (fun i e => decide (triple x y i e = 1)) z) :
    IndependentMarks g := by
  intro s t hst hadj A B hm
  obtain ⟨x,hx,hsep,hdeg⟩ := bipartite_marks hg b hb A B hm
  obtain ⟨z,y,hr,hs,ht,hc,hz⟩ := h x hx hdeg s t hst hadj
  have hl (e) : (g e).1 ≠ (g e).2 := fun he => hb e (congrArg b he)
  refine ⟨_, (hr.independent_iff hg hl hx hdeg (A := A) (B := B) ?_ hs ht).mpr ⟨hc,hz⟩⟩
  exact fun v => ⟨(hm v).1, (hm v).2.1, hsep v⟩

/-- A pair of trails for each first factor suffices for all edge marks.
Only the two specified vertices enter the choice of the trails. -/
theorem independent_of_trails (hg : Quartic g) (b : V → Bool)
    (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (h : ∀ x : E → ZMod 2, Flow g x →
      (∀ v c, ((star g v).filter fun e => x e = c).card = 2) →
      ∀ s t, s ≠ t → (star g s ∩ star g t).Nonempty →
        ∃ (z : V → ZMod 2) (y : E → ZMod 2),
          RealizesMarks g x y z ∧ z s = 1 ∧ z t = 0 ∧
          ∀ c u, OnTrail g x y z c u → ∀ a v,
            (∃ e ∈ star g v, x e = a ∧ y e = c) → u a v = u 0 s) :
    IndependentMarks g := by
  apply independent_of_factors hg b hb
  intro x hx hdeg s t hst hadj
  obtain ⟨z,y,hr,hs,ht,htr⟩ := h x hx hdeg s t hst hadj
  have he : EvenState g univ := by
    have hp : Parity g (fun _ => false) := by intro v; simp
    simpa [color] using even_color hp hg false
  exact ⟨z,y,hr,hs,ht,hr.two_trails hx he hs hdeg htr⟩

#print axioms independent_of_trails

#print axioms independent_of_factors
#print axioms spanning_overlap
#print axioms bipartite_local
end
end RailBridge.Binary

/-!
# Necessary marks on boundary paths

When a cut has a constant second bit in each first color, one mixed class has no edge across that cut.
Its label cannot agree on the overlap with a nonconstant first label.
-/

namespace RailBridge.Binary
open Finset Paired
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V} {x y : E → ZMod 2} {z : V → ZMod 2}

/-- A cut with one value in each first color cannot copy a first component on the overlap. -/
theorem constant_boundary
    (h : RainbowTest g (fun i e => decide (triple x y i e = 1)) z)
    (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    {s : V} (hs : z s = 1) {u b : V → ZMod 2}
    (hu : OnParts g x 0 u) (heq : ∀ v, z v = 1 → u v = b v)
    {a d : ZMod 2} (h0 : ∀ e, x e = 0 → diff g b e ≠ 0 → y e = a)
    (h1 : ∀ e, x e = 1 → diff g b e ≠ 0 → y e = d) :
    ∀ v w, u v = u w := by
  let i : Fin 3 := if a = d then 1 else 2
  have hi : i ≠ 0 := by unfold i; split <;> decide
  let j : Fin 3 × Bool := (i,decide (a = 0))
  have hj : j ≠ (0,false) := fun he => hi (congrArg Prod.fst he)
  have hclass (e) (he : diff g b e ≠ 0) : triple x y i e = a := by
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x e) with hx|hx
    · have hy := h0 e hx he
      unfold i
      split
      · exact hy
      change x e + y e = a
      rw [hx,hy,zero_add]
    · have hy := h1 e hx he
      unfold i
      split
      · exact hy.trans (by assumption : a = d).symm
      case isFalse had =>
        change x e + y e = a
        rw [hx,hy]
        exact (show ∀ p q : ZMod 2, p ≠ q → 1+q=p by decide) _ _ had
  let L : Fin 3 × Bool → V → ZMod 2 := fun k v =>
    (if k = (0,false) then u v else 0) + if k = j then b v else 0
  have hL (k : Fin 3 × Bool) (e)
      (he : e ∈ color (fun f => decide (triple x y k.1 f = 1)) k.2) :
      L k (g e).1 = L k (g e).2 := by
    have he' : decide (triple x y k.1 e = 1) = k.2 := (mem_filter.mp he).2
    apply congrArg₂ (· + ·)
    · by_cases hk : k = (0,false)
      · subst k
        have hx : decide (x e = 1) = false := he'
        have hxe := (show ∀ p : ZMod 2, decide (p = 1) = false → p = 0 by decide) _ hx
        simpa using sub_eq_zero.mp (hu e hxe)
      simp [hk]
    · by_cases hk : k = j
      · subst k
        have hb : diff g b e = 0 := by
          by_contra hn
          change decide (triple x y i e = 1) = decide (a = 0) at he'
          rw [hclass e hn] at he'
          exact (show ∀ p : ZMod 2, decide (p = 1) ≠ decide (p = 0) by decide) _ he'
        simpa using sub_eq_zero.mp hb
      simp [hk]
  have hsum (v) (hv : z v = 1) : (∑ k, L k v) = 0 := by
    simp [L,sum_add_distrib,heq v hv,CharTwo.add_self_eq_zero]
  have hu' (v) (hv : z v = 1) : u v + 0 = u s := by
    have hh := h L hL (fun v w hv hw => (hsum v hv).trans (hsum w hw).symm)
      (0,false) v s hv hs
    simpa [L,hj.symm] using hh
  exact (fixed_from_incidence hc hu (w := fun _ => 0) (fun _ _ => sub_self _) hu').1

omit [DecidableEq V] in
/-- Two crossing edges of the opposite first color have equal second bits. -/
private theorem RealizesMarks.equal_pair [DecidableEq E]
    (hr : RealizesMarks g x y z)
    {u b : V → ZMod 2} (hu : OnParts g x 0 u) (heq : ∀ v, z v = 1 → u v = b v)
    (hpair : (univ.filter fun e => x e = 1 ∧ diff g b e ≠ 0).card = 2) :
    ∃ d, ∀ e, x e = 1 → diff g b e ≠ 0 → y e = d := by
  have hsum : ∑ e ∈ univ.filter (fun e => x e = 1 ∧ diff g b e ≠ 0), y e = 0 := by
    rw [sum_filter]
    calc
      _ = ∑ e, if x e = 1 then y e * diff g b e else 0 := by
        refine sum_congr rfl fun e _ => ?_
        by_cases hd : diff g b e = 0
        · simp [hd]
        have h1 : diff g b e = 1 := (show ∀ r : ZMod 2, r ≠ 0 → r = 1 by decide) _ hd
        simp [h1]
      _ = ∑ v, z v * u v := by
        rw [hr 1 b]
        refine sum_congr rfl fun v _ => ?_
        rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) (z v) with h|h
        · simp [h]
        rw [heq v h]
      _ = 0 := by
        rw [← hr 0 u]
        apply sum_eq_zero
        intro e _
        by_cases h : x e = 0
        · simp [h,hu e h]
        simp [h]
  obtain ⟨e,f,hne,hef⟩ := card_eq_two.mp hpair
  rw [hef,sum_pair hne] at hsum
  refine ⟨y e,fun a hx hd => ?_⟩
  have ha : a ∈ (univ.filter fun e => x e = 1 ∧ diff g b e ≠ 0) :=
    mem_filter.mpr ⟨mem_univ _,hx,hd⟩
  rw [hef,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · rfl
  exact (show ∀ p q : ZMod 2, p+q=0 → q=p by decide) _ _ hsum

/-- A boundary path that contains the difference of the two shores needs a mark. -/
theorem RealizesMarks.boundary_hit [DecidableEq E]
    (hr : RealizesMarks g x y z)
    (hx : ∀ v c, ((Paired.star g v).filter fun e => x e = c).card = 2)
    (h : RainbowTest g (fun i e => decide (triple x y i e = 1)) z)
    (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    {s : V} (hs : z s = 1) {u b : V → ZMod 2}
    (hu : OnParts g x 0 u) (hne : ∃ v w, u v ≠ u w)
    (hpair : (univ.filter fun e => x e = 1 ∧ diff g b e ≠ 0).card = 2)
    {P : Finset V} (hag : ∀ v ∉ P, u v = b v)
    {r : E} (hp : ∀ e, x e = 0 → diff g b e ≠ 0 →
      Relation.ReflTransGen (fun i j => x i = x j ∧ ∃ v ∈ P, i ∈ Paired.star g v ∧ j ∈ Paired.star g v) r e) :
    ∃ v ∈ P, z v = 1 := by
  by_contra! hmiss
  have heq (v) (hv : z v = 1) : u v = b v :=
    hag v (fun hm => hmiss v hm hv)
  obtain ⟨d,hd⟩ := hr.equal_pair hu heq hpair
  have h0 (e) (he : x e = 0) (hbe : diff g b e ≠ 0) : y e = y r := by
    have ht := hp e he hbe
    clear he hbe
    induction ht with
    | refl => rfl
    | @tail a b _ step ih =>
      obtain ⟨he,v,hv,ha,hb⟩ := step
      have hz : z v = 0 := (show ∀ p : ZMod 2, p ≠ 1 → p = 0 by decide) _ (hmiss v hv)
      exact (hr.local_y hx v hz a ha b hb he).symm.trans ih
  obtain ⟨v,w,hvw⟩ := hne
  exact hvw (constant_boundary h hc hs hu heq h0 hd v w)

section Parallel
variable {G A : Type} [Fintype A] [DecidableEq A] {d : A → G × G} {w : A → ZMod 2}

/-- The removal of two parallel edges preserves connectivity and parity if a third remains. -/
private theorem Flow.drop_two {a b c r : A} (hw : Flow d w)
    (hc : Connected d (univ.filter fun i => w i = 1))
    (ha : w a = 1) (hb : w b = 1) (hk : w c = 1) (hr : w r = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (har : a ≠ r) (hbr : b ≠ r)
    (hda : d a = d c) (hdb : d b = d c) :
    ∃ w', Flow d w' ∧ w' r = 1 ∧ (∀ i, w i = 0 → w' i = 0) ∧
      Connected d (univ.filter fun i => w' i = 1) ∧ w' ≠ w := by
  let p (i : A) : ZMod 2 := (if a = i then 1 else 0) + if b = i then 1 else 0
  have hp : Flow d p := by
    intro f
    simp [p,add_mul,sum_add_distrib,ite_mul,diff,hda,hdb,CharTwo.add_self_eq_zero]
  refine ⟨_, hw.add hp, by simp [p,har,hbr,hr], ?_, ?_, ?_⟩
  · intro i hi
    have hai : a ≠ i := fun h => zero_ne_one (hi.symm.trans (h ▸ ha))
    have hbi : b ≠ i := fun h => zero_ne_one (hi.symm.trans (h ▸ hb))
    simp [hi,p,hai,hbi]
  · intro f hf
    have hke := hf c (by simp [p,hac,hbc,hk])
    apply hc f
    intro i hi
    by_cases hai : a = i
    · subst i
      rwa [hda]
    by_cases hbi : b = i
    · subst i
      rwa [hdb]
    exact hf i (by simp [p,hai,hbi,(mem_filter.mp hi).2])
  intro h
  have he := congrFun h a
  simp [p,hab.symm] at he

/-- Three distinct parallel marks contradict minimality for each reserved edge. -/
theorem Flow.three_parallel {r : A} (hw : Flow d w) (hr : w r = 1)
    (hc : Connected d (univ.filter fun i => w i = 1))
    (v : Fin 3 → A) (hv : ∀ i, w (v i) = 1)
    (hin : Function.Injective v) (he : ∀ i j, d (v i) = d (v j)) :
    ∃ w', Flow d w' ∧ w' r = 1 ∧ (∀ i, w i = 0 → w' i = 0) ∧
      Connected d (univ.filter fun i => w' i = 1) ∧ w' ≠ w := by
  have h01 := hin.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hin.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hin.ne (by decide : (1 : Fin 3) ≠ 2)
  by_cases h0 : v 0 = r
  · subst r
    exact hw.drop_two hc (hv 1) (hv 2) (hv 0) hr h12 h01.symm h02.symm
      h01.symm h02.symm (he _ _) (he _ _)
  by_cases h1 : v 1 = r
  · subst r
    exact hw.drop_two hc (hv 0) (hv 2) (hv 1) hr h02 h01 h12.symm
      h01 h12.symm (he _ _) (he _ _)
  exact hw.drop_two hc (hv 0) (hv 1) (hv 2) hr h01 h02 h12 h0 h1 (he _ _) (he _ _)

end Parallel

/-- Three disjoint boundary paths in one parallel class rule out minimal overlaps. -/
theorem RealizesMarks.three_paths [DecidableEq E]
    (hr : RealizesMarks g x y z)
    (hx : ∀ v c, ((Paired.star g v).filter fun e => x e = c).card = 2)
    (h : RainbowTest g (fun i e => decide (triple x y i e = 1)) z)
    (hc : Connected (incidence g x) (univ.filter fun v => z v = 1))
    {s : V} (hs : z s = 1) (P : Fin 3 → Finset V)
    (hd : Pairwise fun i j => Disjoint (P i) (P j))
    (hp : ∀ i j, ∀ v ∈ P i, ∀ w ∈ P j, incidence g x v = incidence g x w)
    (hu : ∀ i, ∃ (u b : V → ZMod 2) (r : E),
      OnParts g x 0 u ∧ (∃ v w, u v ≠ u w) ∧
      (univ.filter fun e => x e = 1 ∧ diff g b e ≠ 0).card = 2 ∧
      (∀ v ∉ P i, u v = b v) ∧
      ∀ e, x e = 0 → diff g b e ≠ 0 →
        Relation.ReflTransGen (fun a f => x a = x f ∧
          ∃ v ∈ P i, a ∈ Paired.star g v ∧ f ∈ Paired.star g v) r e) :
    ∃ w, Flow (incidence g x) w ∧ w s = 1 ∧ (∀ i, z i = 0 → w i = 0) ∧
      Connected (incidence g x) (univ.filter fun i => w i = 1) ∧ w ≠ z := by
  have hh (i) : ∃ v ∈ P i, z v = 1 := by
    obtain ⟨u,b,r,h0,hn,hb,ha,hl⟩ := hu i
    exact hr.boundary_hit hx h hc hs h0 hn hb ha hl
  choose v hv hz using hh
  have hi : Function.Injective v := by
    intro i j heq
    by_contra hne
    exact disjoint_left.mp (hd hne) (hv i) (heq.symm ▸ hv j)
  have hf : Flow (incidence g x) z := by
    apply incidence_flow_iff.mpr
    intro a u hU
    rw [← hr a u]
    apply sum_eq_zero
    intro e _
    by_cases hxe : x e = a
    · simp [hxe,hU e hxe]
    simp [hxe]
  exact hf.three_parallel hs hc v hz hi fun i j => hp i j (v i) (hv i) (v j) (hv j)

#print axioms RealizesMarks.three_paths
#print axioms Flow.three_parallel
#print axioms RealizesMarks.boundary_hit
end
end RailBridge.Binary
