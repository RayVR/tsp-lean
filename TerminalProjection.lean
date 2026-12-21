import TerminalPaths
import EvenComponents

/-!
# Exact reduction to a graph on the terminals

For each state, join two terminals if the state has a path between them.
This path can use nonterminals.
The two tests agree if the other vertices use the full isolation allowance and have paths to terminals when active.
-/

namespace RailBridge
open Finset Uniform
open scoped Classical
noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {g : E → V × V} {S : I → Finset E}
  {p : I → ℝ} {t : ℝ} {T : Finset V} {A : I → Finset V}

omit [Fintype I] in
private theorem path_on_edge (i : I) (e : E) (he : e ∈ S i) :
    (paths g (S i) univ).r (g e).1 (g e).2 := by
  intro z hz
  exact hz e (mem_inter.mpr ⟨he,by simp⟩)

omit [Fintype I] in
private theorem label_on_path {α : Type} [DecidableEq α] (i : I) (f : V → α)
    (hf : ∀ e ∈ S i, f (g e).1 = f (g e).2) {u v : V}
    (h : (paths g (S i) univ).r u v) : f u = f v := by
  have hh := h (fun w => decide (f u = f w))
    (fun e he => by simp only [hf e (mem_inter.mp he).1])
  simpa using hh

omit [Fintype V] [DecidableEq V] [Fintype I] [Fintype E] [DecidableEq E] in
private theorem image_terminals {α : Type} [DecidableEq α] (f : V → α) :
    T.image f = univ.image (fun v : T => f v.val) := by
  ext a
  simp

theorem rank_on_terminals (hT : T.Nonempty) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, ∀ e ∈ S i, (g e).1 ≠ (g e).2 → (g e).1 ∉ A i ∧ (g e).2 ∉ A i)
    (hs : ∀ v ∉ T, (∑ i, if v ∈ A i then p i else 0) = t) :
    RankBound g S p t ↔
      (∀ i, 0 < p i → ∀ v ∉ T, v ∉ A i →
        ∃ u ∈ T, (paths g (S i) univ).r v u) ∧
      RankBound id (fun i => univ.filter fun d : T × T =>
        (paths g (S i) univ).r d.1.val d.2.val) p t := by
  rw [rank_iff_paths hT hp ha hs]
  apply and_congr
  · constructor
    · intro h i hi v hv hn
      let R := paths g (S i) univ
      have he (e) (he : e ∈ S i) : R.r (g e).1 (g e).2 := path_on_edge i e he
      let z (w : V) := decide (R.r v w)
      have hz : ∀ e ∈ S i, z (g e).1 = z (g e).2 := by
        intro e he'
        exact congrArg (fun b : Prop => decide b) (propext (show R.r v (g e).1 ↔ R.r v (g e).2 from
          ⟨fun h' => R.iseqv.trans h' (he e he'),
           fun h' => R.iseqv.trans h' (R.iseqv.symm (he e he'))⟩))
      obtain ⟨u,hu,heq⟩ := h i hi v hv hn z hz
      refine ⟨u,hu,?_⟩
      have htrue : z u = true := heq.symm.trans (decide_eq_true (R.iseqv.refl v))
      exact of_decide_eq_true htrue
    · intro h i hi v hv hn z hz
      obtain ⟨u,hu,hvu⟩ := h i hi v hv hn
      exact ⟨u,hu,label_on_path i z hz hvu⟩
  · constructor
    · intro hr α _ h f hc hf
      let a : T := ⟨hT.choose,hT.choose_spec⟩
      let r (i) := paths g (S i) univ
      let q (i) (v : V) := Quotient.mk (r i) v
      have hfactor (i) : Function.FactorsThrough (f i) (fun v : T => q i v.val) := by
        intro u v he
        exact hc i (u,v) (mem_filter.mpr ⟨mem_univ _,Quotient.exact he⟩)
      let H := Function.extend (fun v : T => v.val) h (fun _ => h a)
      let F (i) := (Function.extend (fun v : T => q i v.val) (f i) (fun _ => f i a)) ∘ q i
      have hh (v : T) : H v.val = h v := Subtype.val_injective.extend_apply _ _ v
      have hF (i) (v : T) : F i v.val = f i v := (hfactor i).extend_apply _ v
      have he (i e) (he : e ∈ S i) : F i (g e).1 = F i (g e).2 := by
        have hq : q i (g e).1 = q i (g e).2 := Quotient.sound (path_on_edge i e he)
        simp only [F,Function.comp_apply,hq]
      have hs' (i) (u) (hu : u ∈ T) (v) (hv : v ∈ T) (huv : H u = H v) : F i u = F i v := by
        have hz := hf i ⟨u,hu⟩ ⟨v,hv⟩
          ((hh ⟨u,hu⟩).symm.trans (huv.trans (hh ⟨v,hv⟩)))
        exact (hF i ⟨u,hu⟩).trans (hz.trans (hF i ⟨v,hv⟩).symm)
      have hh' : T.image H = univ.image h := by
        rw [image_terminals (T := T),show (fun v : T => H v.val) = h from funext hh]
      have hf' (i) : T.image (F i) = univ.image (f i) := by
        rw [image_terminals (T := T),show (fun v : T => F i v.val) = f i from funext (hF i)]
      simpa only [hh',hf'] using hr H F he hs'
    · intro hr α _ h f hc hf
      have hx := hr (fun v : T => h v.val) (fun i (v : T) => f i v.val)
        (fun i _ he => label_on_path i (f i) (hc i) (mem_filter.mp he).2)
        (fun i u v => hf i u.val u.property v.val v.property)
      simpa only [image_terminals (T := T)] using hx

#print axioms rank_on_terminals
end
end RailBridge

/-!
# Graph states at the isolation limit

If each vertex has the full isolation weight, each positive state must connect all vertices or have only loops.
-/

namespace RailBridge
open Finset
open scoped Classical
noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty V]
  {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ}
  {A : I → Finset V}

theorem rank_iff_at_isolation_limit (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, ∀ e ∈ S i, (g e).1 ≠ (g e).2 → (g e).1 ∉ A i ∧ (g e).2 ∉ A i)
    (hs : ∀ v, (∑ i, if v ∈ A i then p i else 0) = t) :
    RankBound g S p t ↔
    ∀ i, 0 < p i → A i = univ ∨ Connected g (S i) := by
  have key (a : V) := rank_iff_paths (singleton_nonempty a) hp ha (fun v _ => hs v)
  constructor
  · intro hr i hi
    by_cases h : A i = univ
    · exact Or.inl h
    obtain ⟨v,hv⟩ : ∃ v, v ∉ A i := by
      by_contra! h'
      exact h (eq_univ_of_forall h')
    right
    intro z hz b c
    have eq (a : V) : z v = z a := by
      by_cases he : v = a
      · rw [he]
      obtain ⟨u,hu,heq⟩ := ((key a).mp hr).1 i hi v (by simpa) hv z hz
      rwa [mem_singleton.mp hu] at heq
    exact (eq b).symm.trans (eq c)
  · intro h
    let a : V := Classical.arbitrary _
    apply (key a).mpr
    constructor
    · intro i hi v _ hv z hz
      have hc := (h i hi).resolve_left (fun he => hv (he.symm ▸ mem_univ _))
      exact ⟨a,mem_singleton_self _,hc z hz v a⟩
    · intro α _ h f _ _
      simp

#print axioms rank_iff_at_isolation_limit
end
end RailBridge
