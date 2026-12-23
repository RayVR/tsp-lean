import MarkedAtoms
import InteriorEdgeRank
import TraceFee

/-!
# The vertex classes in a common refinement

A class with four edges to other classes must be a singleton
when there are at least three classes. Two such classes share at most one edge.
-/

namespace RailBridge.Paired

open Finset

variable {V E Q : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Q] [DecidableEq Q]

abbrev Between (g : E → V × V) (f : V → Q) :=
  {e : E // f (g e).1 ≠ f (g e).2}

def contractEdges (g : E → V × V) (f : V → Q) (e : Between g f) : Q × Q :=
  (f (g e.val).1, f (g e.val).2)

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype Q] in
private theorem contract_boundary (g : E → V × V) (f : V → Q) (l : Q → Bool) :
    boundary (contractEdges g f) l = boundary g (l ∘ f) := by
  let S := univ.filter fun e ↦ f (g e).1 ≠ f (g e).2
  simp only [boundary, contractEdges, Function.comp_apply]
  rw [← sum_subtype S (fun e ↦ by simp [S, Between])
    (fun e ↦ jump (l (f (g e).1)) (l (f (g e).2)))]
  apply sum_subset (subset_univ S)
  intro e _ he
  have hef : f (g e).1 = f (g e).2 := by simpa [S] using he
  simp [hef, jump]

private theorem star_card_eq_boundary {W B : Type} [DecidableEq W] [Fintype B]
    (h : B → W × W) (v : W) :
    (star h v).card = boundary h (fun w ↦ decide (w = v)) := by
  rw [star, card_filter, boundary]
  apply sum_congr rfl
  intro e _
  by_cases h1 : (h e).1 = v <;> by_cases h2 : (h e).2 = v <;> simp [jump, h1, h2]

omit [Fintype V] [DecidableEq E] [Fintype Q] in
theorem contract_cuts {g : E → V × V} {f : V → Q}
    (hg : Quartic g) (hf : Function.Surjective f) :
    ∀ l, PathSubtour.Nonconstant l → 4 ≤ boundary (contractEdges g f) l := by
  intro l hl
  obtain ⟨q, r, hqr⟩ := hl
  obtain ⟨v, rfl⟩ := hf q
  obtain ⟨w, rfl⟩ := hf r
  rw [contract_boundary]
  exact hg.cuts (l ∘ f) ⟨v, w, hqr⟩

theorem contract_atom {g : E → V × V} {f : V → Q}
    (hg : Quartic g) (hs : SixCuts g)
    (hsimple : ∀ v w, v ≠ w → (star g v ∩ star g w).card ≤ 1)
    (hf : Function.Surjective f) (hn : 3 ≤ Fintype.card Q) :
    (∀ l, PathSubtour.Nonconstant l → 4 ≤ boundary (contractEdges g f) l) ∧
      (∀ v, 4 ≤ (star (contractEdges g f) v).card) ∧
      (∀ v w, v ≠ w → (star (contractEdges g f) v).card = 4 →
        (star (contractEdges g f) w).card = 4 →
        (star (contractEdges g f) v ∩ star (contractEdges g f) w).card ≤ 1) := by
  classical
  have hcuts := contract_cuts (g := g) (f := f) hg hf
  have hdegree (q : Q) : 4 ≤ (star (contractEdges g f) q).card := by
    obtain ⟨r, hrq⟩ := Fintype.exists_ne_of_one_lt_card (by omega) q
    rw [star_card_eq_boundary]
    exact hcuts (fun z ↦ decide (z = q)) ⟨q, r, by simp [hrq]⟩
  refine ⟨hcuts, hdegree, ?_⟩
  intro q r hqr hq4 hr4
  have hstar (a : Q) :
      (star (contractEdges g f) a).card =
        boundary g (fun v ↦ decide (f v = a)) := by
    calc
      _ = boundary (contractEdges g f) (fun z ↦ decide (z = a)) :=
        star_card_eq_boundary _ _
      _ = boundary g ((fun z ↦ decide (z = a)) ∘ f) := contract_boundary g f _
      _ = _ := rfl
  have fiber_one (a : Q) (ha4 : (star (contractEdges g f) a).card = 4) :
      ∃ v : V, ∀ u, f u = a ↔ u = v := by
    let T := univ.filter fun v ↦ f v = a
    obtain ⟨v, hv⟩ := hf a
    have hTpos : 0 < T.card := card_pos.mpr ⟨v, by simp [T, hv]⟩
    have herase : 1 < (univ.erase a).card := by
      rw [card_erase_of_mem (mem_univ a), card_univ]
      omega
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (univ.erase a).card)
    obtain ⟨c, hc, hcb⟩ := exists_ne_of_one_lt_card herase b
    have hba : b ≠ a := (mem_erase.mp hb).1
    have hca : c ≠ a := (mem_erase.mp hc).1
    obtain ⟨x, hx⟩ := hf b
    obtain ⟨y, hy⟩ := hf c
    have hxy : x ≠ y := fun h ↦ hcb (by rw [← hx, h, hy])
    have hpair : ({x, y} : Finset V) ⊆ Tᶜ := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [T, hx, hba]
      · have : z = y := by simpa using hz
        subst z
        simp [T, hy, hca]
    have hTc : 2 ≤ Tᶜ.card := by
      rw [← card_pair hxy]
      exact card_le_card hpair
    have hTlt : T.card < 2 := by
      by_contra h
      have hcut := hs T (by omega) hTc
      have hbound : 6 ≤ (star (contractEdges g f) a).card := by
        rw [hstar a]
        simpa [T] using hcut
      omega
    have hT1 : T.card = 1 := by omega
    obtain ⟨w, hTw⟩ := card_eq_one.mp hT1
    refine ⟨w, fun u ↦ ?_⟩
    have hu : f u = a ↔ u ∈ T := by simp [T]
    rw [hu, hTw]
    simp
  obtain ⟨v, hv⟩ := fiber_one q hq4
  obtain ⟨w, hw⟩ := fiber_one r hr4
  have hfv : f v = q := (hv v).2 rfl
  have hfw : f w = r := (hw w).2 rfl
  have hvw : v ≠ w := by
    intro h
    subst w
    exact hqr (hfv.symm.trans hfw)
  have hqmem (e : Between g f) :
      e ∈ star (contractEdges g f) q ↔ e.val ∈ star g v := by
    simp only [star, mem_filter, mem_univ, true_and, contractEdges]
    simp only [hv (g e.val).1, hv (g e.val).2]
  have hrmem (e : Between g f) :
      e ∈ star (contractEdges g f) r ↔ e.val ∈ star g w := by
    simp only [star, mem_filter, mem_univ, true_and, contractEdges]
    simp only [hw (g e.val).1, hw (g e.val).2]
  let C := star (contractEdges g f) q ∩ star (contractEdges g f) r
  have hsub : C.image Subtype.val ⊆ star g v ∩ star g w := by
    intro e heC
    obtain ⟨d, hdC, rfl⟩ := mem_image.mp heC
    obtain ⟨hdq, hdr⟩ := mem_inter.mp hdC
    exact mem_inter.mpr ⟨(hqmem d).mp hdq, (hrmem d).mp hdr⟩
  calc
    C.card = (C.image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (star g v ∩ star g w).card := card_le_card hsub
    _ ≤ 1 := hsimple v w hvw

end RailBridge.Paired

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]

/-- The joint partition records all labels at each vertex. -/
theorem common_labels [Fintype I] (g : E → V × V) (P : Finset E) (l : I → V → V)
    (he : ∀ k e, e ∉ P → l k (g e).1 = l k (g e).2) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Nonempty Q)
      (f : V → Q) (L : I → Q → Q),
      Function.Surjective f ∧
      (∀ k, (univ.image (L k)).card = (univ.image (l k)).card) ∧
      (∀ k v w, l k v = l k w → L k (f v) = L k (f w)) ∧
      (univ.filter (fun e => f (g e).1 ≠ f (g e).2)).card ≤ P.card := by
  let joint : V → I → V := fun v k => l k v
  let Q := Set.range joint
  letI : Fintype Q := Set.finite_range joint |>.fintype
  letI : DecidableEq Q := Classical.decEq Q
  let f : V → Q := fun v => ⟨joint v, Set.mem_range_self v⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨v, hv⟩ := z.property
    refine ⟨v, Subtype.ext ?_⟩
    exact hv
  let labels (k : I) := univ.image (l k)
  let rep (k : I) (y : ↥(labels k)) : V :=
    Classical.choose (mem_image.mp y.property)
  have hrep (k : I) (y : ↥(labels k)) : l k (rep k y) = y.val := by
    exact (Classical.choose_spec (mem_image.mp y.property)).2
  have hcoord (k : I) (z : Q) : z.val k ∈ labels k := by
    obtain ⟨v, hv⟩ := z.property
    rw [← hv]
    exact mem_image_of_mem (l k) (mem_univ v)
  let L : I → Q → Q := fun k z => f (rep k ⟨z.val k, hcoord k z⟩)
  have hL (k : I) (z : Q) : (L k z).val k = z.val k := by
    exact hrep k ⟨z.val k, hcoord k z⟩
  have hL_eq (k : I) (z w : Q) (h : z.val k = w.val k) : L k z = L k w := by
    dsimp only [L]
    congr 2
    exact Subtype.ext h
  have himage (k : I) :
      (univ.image (L k)).image (fun z : Q => z.val k) = univ.image (l k) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      rw [hL]
      exact hcoord k w
    · intro hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨L k (f v), mem_image_of_mem (L k) (mem_univ (f v)), ?_⟩
      rw [hL]
  have hcard (k : I) : (univ.image (L k)).card = (univ.image (l k)).card := by
    rw [← himage k]
    apply (card_image_iff.mpr ?_).symm
    intro z hz w hw hzw
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
    obtain ⟨w', hw', rfl⟩ := mem_image.mp hw
    apply hL_eq
    simpa only [hL] using hzw
  refine ⟨Q, inferInstance, inferInstance, ⟨f (Classical.choice inferInstance)⟩,
    f, L, hf, hcard, ?_, ?_⟩
  · intro k v w hvw
    apply hL_eq
    exact hvw
  · apply card_le_card
    intro e hefilter
    have hne := (mem_filter.mp hefilter).2
    by_cases heP : e ∈ P
    · exact heP
    · exfalso
      apply hne
      apply Subtype.ext
      funext k
      exact he k e heP

#print axioms common_labels

end
end RailBridge.Paired

/-! The four edges at the root count toward the degrees of the interior classes. -/

namespace RailBridge.Paired

open Finset
noncomputable section

variable {V E Q : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Q] [DecidableEq Q]

private def rootLabel (g : E → Option V × Option V) (o : V) (e : E) : V :=
  match g e with
  | (some v, none) => v
  | (none, some v) => v
  | _ => o

/-- The number of root contacts restores the degree bound after root deletion. -/
theorem root_quotient {g : E → Option V × Option V} (o : V) {f : V → Q}
    (hf : Function.Surjective f) (hn : 2 ≤ Fintype.card Q)
    (hg : Quartic g) (hs : SixCuts g) (h4 : 4 ≤ Fintype.card (Option V)) :
    let a := contractEdges (interior g o) f
    ∃ z : Q → ℕ, (∑ v, z v) = 4 ∧
      (∀ v, 4 ≤ (star a v).card + z v) ∧
      ∀ v w, v ≠ w → (star a v).card + z v = 4 →
        (star a w).card + z w = 4 → (star a v ∩ star a w).card ≤ 1 := by
  classical
  let a := contractEdges (interior g o) f
  let z (q : Q) := ((star g none).filter fun e ↦ f (rootLabel g o e) = q).card
  have hzsum : ∑ q, z q = 4 := by
    have hfiber := card_eq_sum_card_fiberwise
      (s := star g none) (t := (univ : Finset Q)) (f := fun e ↦ f (rootLabel g o e))
      (fun _ _ ↦ mem_univ _)
    rw [hg.degree] at hfiber
    simpa [z, filter_filter, and_comm] using hfiber.symm
  have hstar (q : Q) :
      (star a q).card =
        boundary (interior g o) (fun v ↦ decide (f v = q)) := by
    calc
      _ = boundary a (fun r ↦ decide (r = q)) := star_card_eq_boundary _ _
      _ = boundary (interior g o) ((fun r ↦ decide (r = q)) ∘ f) :=
        contract_boundary (interior g o) f _
      _ = _ := rfl
  have haug (q : Q) :
      (star a q).card + z q =
        boundary g (Option.elim' false (fun v ↦ decide (f v = q))) := by
    have hzcard : z q = ∑ e,
        if e ∈ star g none ∧ f (rootLabel g o e) = q then 1 else 0 := by
      dsimp [z]
      rw [card_eq_sum_ones, sum_filter, star, sum_filter]
      apply sum_congr rfl
      intro e _
      rcases he : g e with ⟨_|u, _|v⟩
      · simp [star, he, rootLabel]
      · by_cases hq : f v = q <;> simp [star, he, rootLabel, hq]
      · by_cases hq : f u = q <;> simp [star, he, rootLabel, hq]
      · simp [star, he, rootLabel]
    rw [hstar]
    rw [boundary, boundary, hzcard, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rcases he : g e with ⟨_|u, _|v⟩
    · simp [star, he, interior, rootLabel, Function.comp_apply, jump]
    · by_cases hq : f v = q <;>
        simp [star, he, interior, rootLabel, Function.comp_apply, jump, hq]
    · by_cases hq : f u = q <;>
        simp [star, he, interior, rootLabel, Function.comp_apply, jump, hq]
    · by_cases hu : f u = q <;> by_cases hv : f v = q <;>
        simp [star, he, interior, rootLabel, Function.comp_apply, jump, hu, hv]
  have hdegree (q : Q) : 4 ≤ (star a q).card + z q := by
    rw [haug]
    obtain ⟨r, hrq⟩ := Fintype.exists_ne_of_one_lt_card (by omega) q
    obtain ⟨v, hv⟩ := hf q
    obtain ⟨w, hw⟩ := hf r
    apply hg.cuts
    refine ⟨some v, some w, ?_⟩
    simp [hv, hw, hrq]
  have hfiber (q : Q) (hq4 : (star a q).card + z q = 4) :
      ∃ v : V, ∀ u, f u = q ↔ u = v := by
    let T := (univ.filter fun v ↦ f v = q).image some
    obtain ⟨v, hv⟩ := hf q
    have hTpos : 0 < T.card := card_pos.mpr ⟨some v, by simp [T, hv]⟩
    have hTc : 2 ≤ Tᶜ.card := by
      obtain ⟨r, hrq⟩ := Fintype.exists_ne_of_one_lt_card (by omega) q
      obtain ⟨w, hw⟩ := hf r
      have hpair : ({none, some w} : Finset (Option V)) ⊆ Tᶜ := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · simp [T]
        · have : x = some w := by simpa using hx
          subst x
          simp [T, hw, hrq]
      have hne : (none : Option V) ≠ some w := by simp
      rw [← card_pair hne]
      exact card_le_card hpair
    have hTlt : T.card < 2 := by
      by_cases hlt : T.card < 2
      · exact hlt
      · have hge : 2 ≤ T.card := by omega
        have hcut := hs T hge hTc
        have hfun : (fun x ↦ decide (x ∈ T)) =
            Option.elim' false (fun v ↦ decide (f v = q)) := by
          funext x
          cases x <;> simp [T]
        rw [hfun, ← haug] at hcut
        omega
    have hT1 : T.card = 1 := by omega
    have hfilter : (univ.filter fun v ↦ f v = q).card = 1 := by
      rw [card_image_of_injective _ (Option.some_injective V)] at hT1
      exact hT1
    obtain ⟨w, hw⟩ := card_eq_one.mp hfilter
    refine ⟨w, fun u ↦ ?_⟩
    have hu : f u = q ↔ u ∈ (univ.filter fun v ↦ f v = q) := by simp
    rw [hu, hw]
    simp
  have hsimple := hs.simple hg h4
  refine ⟨z, hzsum, hdegree, ?_⟩
  intro q r hqr hq4 hr4
  obtain ⟨v, hv⟩ := hfiber q hq4
  obtain ⟨w, hw⟩ := hfiber r hr4
  have hfv : f v = q := (hv v).2 rfl
  have hfw : f w = r := (hw w).2 rfl
  have hvw : v ≠ w := by
    intro h
    subst w
    exact hqr (hfv.symm.trans hfw)
  have hqmem (e : Between (interior g o) f) :
      e ∈ star a q ↔ e.val ∈ star (interior g o) v := by
    simp only [a, star, mem_filter, mem_univ, true_and, contractEdges]
    simp only [hv (interior g o e.val).1, hv (interior g o e.val).2]
  have hrmem (e : Between (interior g o) f) :
      e ∈ star a r ↔ e.val ∈ star (interior g o) w := by
    simp only [a, star, mem_filter, mem_univ, true_and, contractEdges]
    simp only [hw (interior g o e.val).1, hw (interior g o e.val).2]
  have hinterior (u : V) : star (interior g o) u ⊆ star g (some u) := by
    intro e he
    rcases hge : g e with ⟨_|x, _|y⟩
    all_goals simp [star, interior, hge] at he ⊢
    all_goals assumption
  let C := star a q ∩ star a r
  have hsub : C.image Subtype.val ⊆ star g (some v) ∩ star g (some w) := by
    intro e heC
    obtain ⟨d, hdC, rfl⟩ := mem_image.mp heC
    obtain ⟨hdq, hdr⟩ := mem_inter.mp hdC
    exact mem_inter.mpr ⟨hinterior v ((hqmem d).mp hdq),
      hinterior w ((hrmem d).mp hdr)⟩
  calc
    C.card = (C.image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (star g (some v) ∩ star g (some w)).card := card_le_card hsub
    _ ≤ 1 := hsimple (some v) (some w) (by simp [hvw])

omit [Fintype Q] in
/-- The two disjoint interior trees survive contraction of the classes. -/
theorem root_connections {g : E → Option V × Option V} (o : V) {f : V → Q}
    (hg : Quartic g) (hf : Function.Surjective f) :
    let a := contractEdges (interior g o) f
    Connected a univ ∧
      ∃ F : Fin 2 → Finset (Between (interior g o) f),
        (∀ j, Connected a (F j)) ∧
        ∀ e, (univ.filter fun j ↦ e ∈ F j).card ≤ 1 := by
  classical
  let a := contractEdges (interior g o) f
  obtain ⟨H, hH, hcount⟩ := interior_trees hg o
  let F (j : Fin 2) := univ.filter fun e : Between (interior g o) f ↦ e.val ∈ H j
  have hconn (j : Fin 2) : Connected a (F j) := by
    intro l hl q r
    obtain ⟨v, hv⟩ := hf q
    obtain ⟨w, hw⟩ := hf r
    have hedge : ∀ e ∈ H j, (l ∘ f) (interior g o e).1 = (l ∘ f) (interior g o e).2 := by
      intro e he
      by_cases hef : f (interior g o e).1 = f (interior g o e).2
      · exact congrArg l hef
      · let d : Between (interior g o) f := ⟨e, hef⟩
        have hd : d ∈ F j := by simp [F, d, he]
        simpa [a, contractEdges, Function.comp_apply, d] using hl d hd
    rw [← hv, ← hw]
    exact hH j (l ∘ f) (by simpa using hedge) v w
  refine ⟨connected_mono (hconn 0) (subset_univ _), F, hconn, ?_⟩
  intro e
  simpa [F] using hcount e.val

end
end RailBridge.Paired
