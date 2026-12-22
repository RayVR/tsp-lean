import LivePrices

/-!
# Root prices from connected colors

A change of labels makes the selected root the open vertex. The connected-color
law then supplies the root prices and the common tour distribution.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]

private def rootGraph (u : V) (g : E → V × V) :
    E → Option {v : V // v ≠ u} × Option {v : V // v ≠ u} :=
  let e := Equiv.optionSubtypeNe u
  fun d => (e.symm (g d).1,e.symm (g d).2)

omit [Fintype V] [DecidableEq E] in
private theorem live_root_star (u : V) (g : E → V × V)
    (q : Option {v : V // v ≠ u}) :
    star (rootGraph u g) q = star g ((Equiv.optionSubtypeNe u) q) := by
  ext d
  simp only [star,mem_filter,mem_univ,true_and,rootGraph]
  simp only [Equiv.symm_apply_eq]

omit [Fintype V] [DecidableEq E] in
private theorem root_quartic (u : V) {g : E → V × V}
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
private theorem root_six (u : V) {g : E → V × V}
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

theorem TwoLive.rooted [Nontrivial V] {g : E → V × V} (h : TwoLive g)
    (hg : Quartic g) (h6 : SixCuts g) (u : V) : RootedPrices g u := by
  let e := Equiv.optionSubtypeNe u
  let G := rootGraph u g
  have ho : OpenPrices G :=
    (h.root_relabel u).prices (root_quartic u hg) (root_six u h6)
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
  refine ⟨x,H,?_,?_,?_,?_⟩
  · intro v
    have hv := hx (e.symm v)
    rw [live_root_star,e.apply_symm_apply] at hv
    exact hv
  · intro d hd
    apply hroot d
    rwa [live_root_star,show e none = u by simp [e]]
  · obtain ⟨v,hvu⟩ := exists_ne u
    let r : {v : V // v ≠ u} := ⟨v,hvu⟩
    intro c f hf i j hi hj
    have hflat : ∀ d ∈ color x c ∪ H,
        (fun q : {v : V // v ≠ u} => f q.val) (interior G r d).1 =
          (fun q : {v : V // v ≠ u} => f q.val) (interior G r d).2 := by
      intro d hd
      have heq := hf d hd
      by_cases h1 : (g d).1 = u <;> by_cases h2 : (g d).2 = u <;>
        simp [interior,G,rootGraph,e,h1,h2] at heq ⊢
      exact heq
    exact hconn r c (fun q => f q.val) hflat ⟨i,hi⟩ ⟨j,hj⟩
  · have hsum : (∑ v, D v x) = ∑ v, C v x := by
      have hs := Equiv.sum_comp e (fun v => C v x)
      rw [Fintype.sum_option] at hs
      simpa [D,e,congrFun hzero x] using hs
    rw [hsum] at hcost
    exact hcost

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

#print axioms TwoLive.rooted
#print axioms TwoLive.tours
end
end RailBridge.Paired
