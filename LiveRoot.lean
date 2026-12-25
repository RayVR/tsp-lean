import LivePrices
import CycleGirth
import OddComparison

/-!
# Root prices after a change of vertex labels

A change of labels makes the selected root the open vertex.
Apply the open price bound for connected colors or long cycles.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]

def rootGraph (u : V) (g : E → V × V) :
    E → Option {v : V // v ≠ u} × Option {v : V // v ≠ u} :=
  let e := Equiv.optionSubtypeNe u
  fun d => (e.symm (g d).1,e.symm (g d).2)

omit [Fintype V] [DecidableEq E] in
theorem live_root_star (u : V) (g : E → V × V)
    (q : Option {v : V // v ≠ u}) :
    star (rootGraph u g) q = star g ((Equiv.optionSubtypeNe u) q) := by
  ext d
  simp only [star,mem_filter,mem_univ,true_and,rootGraph]
  simp only [Equiv.symm_apply_eq]

omit [Fintype V] [DecidableEq E] in
theorem rootGraph_parity {g : E → V × V} {x : E → Bool} {u : V} :
    Parity (rootGraph u g) x ↔ Parity g x := by
  let e := Equiv.optionSubtypeNe u
  constructor
  · intro hx v
    have h := hx (e.symm v)
    rw [live_root_star,e.apply_symm_apply] at h
    exact h
  intro hx v
  rw [live_root_star]
  exact hx _

omit [Fintype V] [DecidableEq E] [Fintype E] in
theorem rootGraph_away {g : E → V × V} {Y : Finset E} {u : V} :
    Away (rootGraph u g) none Y ↔ Away g u Y := by
  let e := Equiv.optionSubtypeNe u
  have he (v) : e.symm v = none ↔ v = u := by rw [e.symm_apply_eq]; simp [e]
  constructor
  · intro h z hz i j hi hj
    have h' := h (z ∘ e) (by
      intro d hd hl hr
      change z (e (e.symm (g d).1)) = z (e (e.symm (g d).2))
      rw [e.apply_symm_apply,e.apply_symm_apply]
      exact hz d hd (mt (he _).mpr hl) (mt (he _).mpr hr))
        (e.symm i) (e.symm j) (mt (he _).mp hi) (mt (he _).mp hj)
    simpa using h'
  intro h z hz i j hi hj
  have h' := h (z ∘ e.symm) (fun d hd hl hr =>
      hz d hd (mt (he _).mp hl) (mt (he _).mp hr)) (e i) (e j)
      (fun h => hi (e.injective (h.trans (by simp [e]))))
      (fun h => hj (e.injective (h.trans (by simp [e]))))
  simpa using h'

omit [Fintype V] [DecidableEq E] in
theorem root_quartic (u : V) {g : E → V × V}
    (hg : Quartic g) : Quartic (rootGraph u g) := by
  let e := Equiv.optionSubtypeNe u
  refine ⟨fun q => by rw [live_root_star]; exact hg.degree (e q),?_⟩
  intro f hf
  let z : V → Bool := f ∘ e.symm
  have hz : PathSubtour.Nonconstant z := by
    obtain ⟨a,b,hab⟩ := hf
    exact ⟨e a,e b,by simpa [z] using hab⟩
  simpa [boundary,rootGraph,z,e] using hg.cuts z hz

omit [DecidableEq E] in
theorem root_six (u : V) {g : E → V × V}
    (h6 : SixCuts g) : SixCuts (rootGraph u g) := by
  let e := Equiv.optionSubtypeNe u
  intro T hT hTc
  let U : Finset V := T.map e.toEmbedding
  have hU : U.card = T.card := card_map _
  have hUc : Uᶜ.card = Tᶜ.card := by
    rw [card_compl,card_compl,hU]
    exact congrArg (fun n => n - T.card) (Fintype.card_congr e).symm
  have hb := h6 U (by omega) (by omega)
  simpa [boundary,rootGraph,U,e] using hb

omit [Fintype V] in
private theorem TwoLive.root_relabel {g : E → V × V} (h : TwoLive g) (u : V) :
    TwoLive (rootGraph u g) := by
  let e := Equiv.optionSubtypeNe u
  intro s t hst hadj A B hm
  let A' : V → E := fun v => A (e.symm v)
  let B' : V → E := fun v => B (e.symm v)
  have hm' (v : V) : A' v ∈ star g v ∧ B' v ∈ star g v ∧ A' v ≠ B' v := by
    have hh := hm (e.symm v)
    rw [live_root_star,e.apply_symm_apply] at hh
    exact hh
  have hadj' : (star g (e s) ∩ star g (e t)).Nonempty := by
    simpa [live_root_star] using hadj
  obtain ⟨a,hsa,hta,I,inst,p,x,hp,htot,hx,hconn,hs,ha,hexact,hupper,hlast⟩ :=
    h (e s) (e t) (e.injective.ne hst) hadj' A' B' hm'
  refine ⟨e.symm a,?_,?_,I,inst,p,x,hp,htot,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hEq
    apply hsa
    rw [hEq,e.apply_symm_apply]
  · intro hEq
    apply hta
    rw [hEq,e.apply_symm_apply]
  · intro i q
    simpa [live_root_star] using hx i (e q)
  · intro i c z hz q r hq hr
    let z' : V → Bool := z ∘ e.symm
    have hz' : Flat g (color (x i) c) z' := by
      intro d hd
      exact hz d hd
    simpa [z'] using hconn i c z' hz' (e q) (e r)
      (by simpa [live_root_star] using hq) (by simpa [live_root_star] using hr)
  · intro i c
    simpa [live_root_star] using hs i c
  · intro i c
    rw [live_root_star,e.apply_symm_apply]
    exact ha i c
  · intro q
    simpa [A',B'] using hexact (e q)
  · intro q d hd' f hf'
    exact hupper (e q) d (by simpa [live_root_star] using hd') f
      (by simpa [live_root_star] using hf')
  · intro i hi d hd'
    have hh := hlast i (by simpa [A',B'] using hi) d
      (by simpa [live_root_star] using hd')
    simpa [A'] using hh

private theorem rooted_of_open [Nontrivial V] {g : E → V × V} (u : V)
    (ho : OpenPrices (rootGraph u g)) : RootedPrices g u := by
  let e := Equiv.optionSubtypeNe u
  let G := rootGraph u g
  intro w hw C hC hzero
  let D : {v : V // v ≠ u} → (E → Bool) → ℝ :=
    fun v => C (e (some v))
  have hD (v : {v : V // v ≠ u}) : StarPrice (star G (some v)) (D v) := by
    rw [live_root_star]
    exact hC (e (some v))
  obtain ⟨P,hP,hreply⟩ := ho w hw D hD
  have hProot : StarPrice (star g u) P := by
    rw [live_root_star] at hP
    simpa [e] using hP
  refine ⟨P,hProot,?_⟩
  intro y hy
  have hy' : Even (∑ d ∈ star G none, (y d).toNat) := by
    rw [live_root_star]
    simpa [e] using hy
  obtain ⟨x,H,hx,hroot,hconn,hcost⟩ := hreply y hy'
  refine ⟨x,H,rootGraph_parity.mp hx,?_,?_,?_⟩
  · intro d hd
    apply hroot d
    rwa [live_root_star,show e none = u by simp [e]]
  · obtain ⟨v,hvu⟩ := exists_ne u
    exact fun b => rootGraph_away.mp (away_of_interior (hconn ⟨v,hvu⟩ b))
  · have hsum : (∑ v, D v x) = ∑ v, C v x := by
      have hs := Equiv.sum_comp e (fun v => C v x)
      rw [Fintype.sum_option] at hs
      simpa [D,e,congrFun hzero x] using hs
    rw [hsum] at hcost
    exact hcost

theorem TwoLive.rooted [Nontrivial V] {g : E → V × V} (h : TwoLive g)
    (hg : Quartic g) (h6 : SixCuts g) (u : V) : RootedPrices g u :=
  rooted_of_open u ((h.root_relabel u).prices (root_quartic u hg) (root_six u h6))

open CycleMidpoint Uniform

section
variable [Nontrivial V] {g : E → V × V}
    (h4 : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ d, (g d).1 ≠ (g d).2) (h6 : SixCuts g)
    (hcost : ∀ u : V, CircuitCuts g u 13 2 ∨
      ∀ (L : Finset (Finset V)) (K : Finset (Finset E)),
      (L : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ L, u ∉ A ∧ (border g A).card < 24 ∧
        (∃ X, Circuit g X ∧ vertices g X ⊆ A) ∧ (∃ X, Circuit g X ∧ vertices g X ⊆ Aᶜ)) →
      (K : Set (Finset E)).PairwiseDisjoint id →
      (∀ X ∈ K, Circuit g X ∧ X.card < 11) →
      11 * (∑ A ∈ L, (2 * min 11 A.card + 2 - (border g A).card)) +
        12 * (∑ X ∈ K, (11 - X.card)) ≤ 196)

omit [Nontrivial V] in
include hg hl in
private theorem cyclic_cost {n k c : ℕ} (u : V)
    (hcost : CircuitCuts g u c k ∨
      ∀ (L : Finset (Finset V)) (K : Finset (Finset E)),
      (L : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ L, u ∉ A ∧ (border g A).card < 24 ∧
        (∃ X, Circuit g X ∧ vertices g X ⊆ A) ∧ (∃ X, Circuit g X ∧ vertices g X ⊆ Aᶜ)) →
      (K : Set (Finset E)).PairwiseDisjoint id →
      (∀ X ∈ K, Circuit g X ∧ X.card < 11) →
      11 * (∑ A ∈ L, (2 * min 11 A.card + 2 - (border g A).card)) +
        12 * (∑ X ∈ K, (11 - X.card)) + 20 * n ≤ 196)
    (o : Rest u) (P : Finset E) :
    let G := rootGraph u g
    let Q := clusters (interior G o) (univ \ P) univ
    CircuitCuts G none c k ∨
    ∀ m : Finset (Rest u) → ℝ, (∀ B ∈ Q.parts, m B ≤ 1/3) →
      (∑ B ∈ Q.parts, max (6 * m B - 1) 0) ≤ n →
    ∃ z : Finset (Rest u) → ℝ, (∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) ∧
      CircuitPackingBound G Q z (2 + P.card / 6 -
        ∑ B ∈ Q.parts, (2 * z B + (1 - z B) * m B)) := by
  let e := Equiv.optionSubtypeNe u
  intro G Q
  have circuit (X) (hX : Circuit G X) : Circuit g X := by
    refine ⟨hX.ne,fun f => ?_,fun Y hY hn hy => hX.minimal _ hY hn ?_⟩
    · simpa only [G,rootGraph,e,Function.comp_apply,Equiv.apply_symm_apply] using hX.even (f ∘ e)
    exact fun f => hy (f ∘ e.symm)
  have hv (X) (v : V) (hv : v ∈ vertices g X) : e.symm v ∈ vertices G X := by
    rcases mem_union.mp hv with h|h <;> obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    · exact (ends_mem hd).1
    exact (ends_mem hd).2
  have he (S) : border g (e.finsetCongr S) = border G S := by
    simp [Equiv.finsetCongr_apply,border,G,rootGraph,e]
  have disj (L : Finset (Finset (Option (Rest u))))
      (hL : (L : Set (Finset (Option (Rest u)))).PairwiseDisjoint id) :
      (↑(L.image e.finsetCongr) : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hn
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hA
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hB
    exact (disjoint_map e.toEmbedding).mpr (hL hs ht (fun h => hn (congrArg _ h)))
  rcases hcost with hcuts|hcost
  · left
    intro L hsize hL hA
    have h := hcuts (L.image e.finsetCongr) (by
      rwa [card_image_of_injective _ e.finsetCongr.injective]) (disj L hL) (by
      intro S hs
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
      obtain ⟨ho,hj,X,hX,hx⟩ := hA A ha
      refine ⟨by simpa [Equiv.finsetCongr_apply,e] using ho,?_,X,circuit _ hX,?_⟩
      · intro v hv w hw y hy
        obtain ⟨v',hv',rfl⟩ := mem_map.mp hv
        obtain ⟨w',hw',rfl⟩ := mem_map.mp hw
        refine hj v' hv' w' hw' (y ∘ e) ?_
        intro d hd
        have hd' := (mem_inter.mp hd).2
        simp only [mem_inside,G,rootGraph] at hd'
        simpa only [G,rootGraph,e,Function.comp_apply,Equiv.apply_symm_apply] using
          hy d (by simpa [Equiv.finsetCongr_apply,e] using hd')
      intro v h
      rcases mem_insert.mp (hx (hv X v h)) with hv'|hv'
      · exact mem_insert.mpr (.inl (by simpa [e] using (e.symm_apply_eq.mp hv')))
      exact mem_insert.mpr (.inr (mem_map.mpr ⟨e.symm v,hv',e.apply_symm_apply v⟩)))
    rwa [card_image_of_injective _ e.finsetCongr.injective,
      sum_image e.finsetCongr.injective.injOn,show (fun A => (border g (e.finsetCongr A)).card) =
        (fun A => (border G A).card) by funext A; rw [he]] at h
  right
  intro m hm he'
  by_contra hf
  obtain ⟨L,K,hL,hcut,hK,hshort,hbad⟩ :=
    cyclic_obstruction (root_quartic u hg) (fun d => e.symm.injective.ne (hl d)) o P m hm he' hf
  have hc := hcost _ _ (disj L hL) (by
    intro S hs
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨ho,hn,⟨X,hX,hx⟩,⟨Y,hY,hy⟩⟩ := hcut A ha
    rw [he]
    refine ⟨by simpa [Equiv.finsetCongr_apply,e] using ho,hn,⟨X,circuit X hX,fun v h => ?_⟩,⟨Y,circuit Y hY,fun v h => ?_⟩⟩
    · exact mem_map.mpr ⟨e.symm v,hx (hv _ _ h),e.apply_symm_apply v⟩
    apply mem_compl.mpr
    intro hm
    obtain ⟨v',hv',rfl⟩ := mem_map.mp hm
    exact (mem_compl.mp (hy (hv _ _ h))) (by simpa using hv')) hK
      (fun X hx => ⟨circuit X (hshort X hx).1,(hshort X hx).2⟩)
  rw [sum_image e.finsetCongr.injective.injOn] at hc
  have hsize (S) : (e.finsetCongr S).card = S.card := card_map _
  simp only [he,hsize] at hc
  exact (not_lt.mpr hc) hbad

include h4 hg hl h6 hcost

/-- The shore and circuit counts suffice at every root. -/
theorem cyclic_rooted (u : V) : RootedPrices g u := by
  let e := Equiv.optionSubtypeNe u
  apply rooted_of_open u
  apply RootedPrices.to_open (root_quartic u hg)
  intro w hw C hC h0
  obtain ⟨a,ha⟩ := exists_ne u
  by_cases hcuts : CircuitCuts (rootGraph u g) none 13 2
  · exact matching_reply (by rwa [Fintype.card_congr e]) (root_quartic u hg)
      (fun d => e.symm.injective.ne (hl d)) (root_six u h6) hw hC h0 ⟨a,ha⟩ hcuts
  refine circuit_packing_reply (by rwa [Fintype.card_congr e]) (root_quartic u hg)
    (fun d => e.symm.injective.ne (hl d)) (root_six u h6) hw hC h0 ⟨a,ha⟩ ?_
  intro l _
  right
  exact ((cyclic_cost hg hl (n := 0) (k := 2) (c := 13) u (by simpa using hcost u)
    ⟨a,ha⟩ (univ.filter fun d => l < w d)).resolve_left hcuts)
      (fun _ => 1/6) (fun _ _ => by norm_num) (by norm_num)

omit hcost in
/-- The comparison uses exactly two differences. When the specified vertex
differs from the root, its monochrome price is unrestricted. -/
theorem cyclic_comparison (u t : V) {r : Fin 4 → E} {w : E → ℝ}
    (hcost : (∀ e, w e = 0) ∨ CircuitCuts g u 13 2 ∨
      ∀ (L : Finset (Finset V)) (K : Finset (Finset E)),
      (L : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ L, u ∉ A ∧ (border g A).card < 24 ∧
        (∃ X, Circuit g X ∧ vertices g X ⊆ A) ∧ (∃ X, Circuit g X ∧ vertices g X ⊆ Aᶜ)) →
      (K : Set (Finset E)).PairwiseDisjoint id →
      (∀ X ∈ K, Circuit g X ∧ X.card < 11) →
      11 * (∑ A ∈ L, (2 * min 11 A.card + 2 - (border g A).card)) +
        12 * (∑ X ∈ K, (11 - X.card)) + (if t = u then 0 else 40) ≤ 196)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (k s : Fin 4) {f : E}
    (hf : (t = u ∧ f ∉ star g u) ∨ (t ≠ u ∧ r k ≠ f ∧ f ∈ star g t))
    (hw : ∀ d, 0 ≤ w d) {C : V → (E → Bool) → ℝ}
    (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v))
    (hc : t ≠ u → ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = star g t ∧
      ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ x, C t x = z (cutState (x ∘ p)))
    (h0 : C u = fun _ => 0) :
    ∃ j y H, testRows g u r s j y H ∧
      (∑ i, if y i (r k) = y i f then 0 else 1 : ℕ) = 2 ∧
      (∑ i, rowExcess w C (y i) (H i)) ≤ 0 := by
  let e := Equiv.optionSubtypeNe u
  let G := rootGraph u g
  have hroot : star G none = star g u := by simp [G,live_root_star]
  have hp : Ports G r := ⟨hr,hi.trans hroot.symm⟩
  have hp' : Ports G (r ∘ firstPort k) := by
    refine ⟨hr.comp (firstPort_injective _),?_⟩
    rw [← image_image,firstPort_image,hp.2]
  have hC' (v) (h : v ≠ e.symm t) : StarPrice (star G v) ((C ∘ e) v) := by
    rw [live_root_star]
    exact hC (e v) (fun k => h (e.eq_symm_apply.mpr k))
  have he : e.symm t = none ↔ t = u := by
    rw [Equiv.symm_apply_eq]
    simp [e]
  have hcost' (d) (hd : 0 < w d) :=
    cyclic_cost hg hl (n := if e.symm t = none then 0 else 2) (k := 2) (c := 13) u (by
      have hbound := hcost.resolve_left (fun h => (ne_of_gt hd) (h d))
      simp only [he]
      by_cases h : t = u <;> simpa [h] using hbound)
  obtain ⟨a,ha⟩ := exists_ne u
  obtain ⟨j,y,H,⟨hj,hy,haway,hstate⟩,hcount,hprice⟩ :=
    circuit_comparison (root_quartic u hg) (fun d => e.symm.injective.ne (hl d))
      (root_six u h6) (by rwa [Fintype.card_congr e]) (t := e.symm t) (f := f)
      hp' s (by
        rw [hroot,show star G (e.symm t) = star g t by rw [live_root_star,e.apply_symm_apply]]
        simpa only [ne_eq,he,Function.comp_apply,firstPort_zero] using hf)
      hw hC' (by
        rw [show star G (e.symm t) = star g t by rw [live_root_star,e.apply_symm_apply]]
        intro hn
        simpa only [Function.comp_apply,e.apply_symm_apply] using hc (mt he.mpr hn))
      (by simpa [e]) ⟨a,ha⟩ (fun _ h ⟨d,hd⟩ => hcost' d (h.trans_lt hd) ⟨a,ha⟩ _)
  refine ⟨j,y,H,⟨hj,fun i => rootGraph_parity.mp (hy i),
    fun i b => rootGraph_away.mp (haway i b),fun i => ?_⟩,?_,?_⟩
  · exact (cutState_firstPort (y i ∘ r) (hp.even (hy i)) k).symm.trans (hstate i)
  · simpa only [Function.comp_apply,firstPort_zero] using hcount
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hprice
  unfold rowExcess
  rw [← Equiv.sum_comp e (fun v => C v (y i))]
  rfl

open FractionalCuts TSPRealTours in
/-- One distribution attains the strict bound for every symmetric metric. -/
theorem cyclic_tours (r : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 2 / (3 * (Fintype.card V : ℝ))) *
          objective c (graphPoint 4 g) := by
  exact half_tours_of_rooted_prices hg hl (cyclic_rooted h4 hg hl h6 hcost) r

end

/-- With girth at least eleven, only disjoint narrow shores can cost extra. -/
theorem long_cycle_rooted [Nontrivial V] {g : E → V × V}
    (h4 : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ d, (g d).1 ≠ (g d).2) (h6 : SixCuts g)
    (hgirth : ∀ X, Circuit g X → 11 ≤ X.card)
    (hcut : ∀ L : Finset (Finset V), (L : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ L, 11 ≤ A.card ∧ 11 ≤ Aᶜ.card ∧ (border g A).card < 24) →
      (∑ A ∈ L, (24 - (border g A).card)) ≤ 17)
    (u : V) : RootedPrices g u := by
  apply cyclic_rooted h4 hg hl h6 _ u
  intro a
  right
  intro L K hd hL _ hK
  have hk : K = ∅ := by
    by_contra h
    obtain ⟨X,hx⟩ := nonempty_iff_ne_empty.mpr h
    exact not_lt.mpr (hgirth X (hK X hx).1) (hK X hx).2
  have hsize (A : Finset V) (ha : ∃ X, Circuit g X ∧ vertices g X ⊆ A) :
      11 ≤ A.card := by
    obtain ⟨X,hX,ht⟩ := ha
    exact (hgirth X hX).trans (hX.card_le.trans (card_le_card ht))
  have hc := hcut L hd (fun A ha => ⟨hsize _ (hL A ha).2.2.1,hsize _ (hL A ha).2.2.2,
    (hL A ha).2.1⟩)
  have hsum : (∑ A ∈ L, (2 * min 11 A.card + 2 - (border g A).card)) ≤
      ∑ A ∈ L, (24 - (border g A).card) := by
    exact sum_le_sum fun _ _ => by omega
  rw [hk,sum_empty]
  omega

open FractionalCuts TSPRealTours in
theorem TwoLive.tours [Nontrivial V] {g : E → V × V} (h : TwoLive g)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g) (r : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 2 / (3 * (Fintype.card V : ℝ))) *
          objective c (graphPoint 4 g) := by
  exact half_tours_of_rooted_prices hg hl (fun u => h.rooted hg h6 u) r

#print axioms cyclic_rooted
#print axioms cyclic_comparison
#print axioms cyclic_tours
#print axioms long_cycle_rooted
#print axioms TwoLive.rooted
#print axioms TwoLive.tours
end
end RailBridge.Paired
