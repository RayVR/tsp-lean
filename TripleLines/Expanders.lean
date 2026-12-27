import TripleLines.Expansion
import BranchRows.SixGraph

/-!
# A coloring obstruction on simple bipartite quartic expanders
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

section

open Branch

variable {V E : Type} {g : E ⊕ Fin 3 → V × V}

def minority {A : Type} [Fintype A] (f : A → Bool) (b : Bool) :=
  ∑ x, jump (f x) b

theorem minority_card {A : Type} [Fintype A] (f : A → Bool) (b : Bool) :
    minority f b = (univ.filter fun v => f v ≠ b).card := by
  simp [minority,card_filter,jump]

theorem six_iff {A D : Type} [Fintype A] [Fintype D] [DecidableEq A] (d : D → A × A) :
    SixCuts d ↔ ∀ f : A → Bool, (∀ b, 2 ≤ minority f b) → 6 ≤ boundary d f := by
  constructor
  · intro h f hf
    let U := univ.filter fun x => f x = true
    have hu : Uᶜ = univ.filter (fun x => f x ≠ true) := by ext; simp [U]
    have h0 := hf false
    have h1 := hf true
    rw [minority_card] at h0 h1
    have hh := h U (by simpa [U] using h0) (by rwa [hu])
    simpa [U] using hh
  intro h U hU hV
  apply h
  intro b
  rw [minority_card]
  cases b
  · simpa using hU
  have h' : (univ.filter fun v => decide (v ∈ U) ≠ true) = Uᶜ := by ext; simp
  rwa [h']

def oldPins (g : E ⊕ Fin 3 → V × V) (f : V → Bool) (w : Hub) :=
  f (side (g (.inr w.2)) w.1)

def residue [Fintype E] (g : E ⊕ Fin 3 → V × V) (f : V → Bool) :=
  ∑ e, jump (f (g (.inl e)).1) (f (g (.inl e)).2)

def differences (x y : Hub → Bool) := ∑ w, jump (x w) (y w)

variable [Fintype V] [Fintype E]

def exposed {W : Type} (a : Fin 3 → W × W) (y : W → Bool) (w : Hub) :=
  y (side (a w.2) w.1)

omit [Fintype V] in
theorem inserted_boundary {W F : Type} [Fintype F] (g : E ⊕ Fin 3 → V × V)
    (d : F → W × W) (a : Fin 3 → W × W) (f : V ⊕ W → Bool) :
    boundary (extend g d a) f = residue g (f ∘ Sum.inl) +
      (differences (oldPins g (f ∘ Sum.inl)) (exposed a (f ∘ Sum.inr)) +
        boundary d (f ∘ Sum.inr)) := by
  rw [boundary,Fintype.sum_sum_type,Fintype.sum_sum_type,differences,
    ← Equiv.sum_comp (Equiv.prodComm (Fin 3) Bool) (fun w =>
      jump (oldPins g (f ∘ Sum.inl) w) (exposed a (f ∘ Sum.inr) w))]
  simp [Fintype.sum_prod_type,Fintype.sum_bool,residue,boundary,oldPins,exposed,extend,side]

theorem compare_ports (x y : Hub → Bool) (b : Bool) :
    minority x b ≤ differences x y + minority y b ∧
    minority y b ≤ differences x y + minority x b := by
  have h : ∀ a d z, jump a z ≤ jump a d + jump d z ∧
      jump d z ≤ jump a d + jump a z := by decide
  unfold differences minority
  rw [← sum_add_distrib,← sum_add_distrib]
  exact ⟨sum_le_sum fun _ _ => (h _ _ _).1,sum_le_sum fun _ _ => (h _ _ _).2⟩

#print axioms inserted_boundary

/-- No city meets all three edges that the insertion replaces. -/
def spread (g : E ⊕ Fin 3 → V × V) :=
  ∀ v, ∃ i, (g (.inr i)).1 ≠ v ∧ (g (.inr i)).2 ≠ v

theorem one_pin [DecidableEq V] (hs : spread g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {f : V → Bool} {b : Bool} (hf : minority f b = 1) :
    minority (oldPins g f) b ≤ 2 ∧
    boundary g f = residue g f + minority (oldPins g f) b := by
  rw [minority_card] at hf
  obtain ⟨x,hx⟩ := card_eq_one.mp hf
  have h (v) : f v ≠ b ↔ v = x := by
    simpa only [mem_filter,mem_univ,true_and,mem_singleton] using
      (show v ∈ univ.filter (fun w => f w ≠ b) ↔ v ∈ ({x} : Finset V) by rw [hx])
  let j (i : Fin 3) := jump (f (g (.inr i)).1) (f (g (.inr i)).2)
  have hj (i) : jump (f (g (.inr i)).2) b + jump (f (g (.inr i)).1) b = j i := by
    have he : f (g (.inr i)).1 = b ∨ f (g (.inr i)).2 = b := by
      by_contra! hh
      exact hl _ (((h _).mp hh.1).trans ((h _).mp hh.2).symm)
    exact (by decide : ∀ y z t, y = t ∨ z = t → jump z t + jump y t = jump y z) _ _ _ he
  have hp : minority (oldPins g f) b = ∑ i, j i := by
    simp only [minority,oldPins,Fintype.sum_prod_type,Fintype.sum_bool,side,
      Bool.false_eq_true,↓reduceIte,← sum_add_distrib,hj]
  rw [hp,boundary,Fintype.sum_sum_type]
  refine ⟨?_,rfl⟩
  obtain ⟨i,hi,hi'⟩ := hs x
  have h0 : j i = 0 := by
    have h₁ := not_not.mp (mt (h _).mp hi)
    have h₂ := not_not.mp (mt (h _).mp hi')
    simp [j,jump,h₁,h₂]
  have h1 (u) : j u ≤ 1 := by unfold j jump; split <;> simp
  rw [Fin.sum_univ_three]
  have := h1 0
  have := h1 1
  have := h1 2
  fin_cases i <;> simp at h0 <;> omega

#print axioms one_pin

end

/-! ## Every proper cut with two cities on each side has six or more edges -/

section

open Branch

variable {V E : Type} {g : E ⊕ Fin 3 → V × V}

variable [Fintype V] [Fintype E] [DecidableEq V]

private theorem block_lower (y : Hub → Bool) {b : Bool} (h : 2 ≤ minority y b) :
    6 ≤ boundary corners y + minority y b := by
  apply blockCutSix_ports
  rwa [← minority_card]

private theorem single_lower (y : Hub → Bool) {b : Bool} (h : minority y b = 1) :
    3 ≤ boundary corners y := by
  apply blockCutSix_three
  by_contra hn
  have he (v) : y v = y (false,0) :=
    Classical.byContradiction fun hne => hn ⟨v,(false,0),hne⟩
  have h' : minority y b = 6 * jump (y (false,0)) b := by
    unfold minority
    simp_rw [show ∀ v, jump (y v) b = jump (y (false,0)) b from fun v =>
      congrArg (jump · b) (he v)]
    simp [Hub]
  omega

variable {W F : Type} [Fintype W] [Fintype F] {d : F → W × W} {a : Fin 3 → W × W}

/-- A shore with two old cities on each side uses the original cut.
Otherwise count the links and the internal cut in the inserted graph. -/
theorem substitution_six [DecidableEq W] (h6 : SixCuts g) (hs : spread g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (hcost : ∀ f, boundary g (f ∘ Sum.inl) ≤ boundary (extend g d a) f)
    (hmany : ∀ (y : W → Bool) {b}, 2 ≤ minority y b →
      6 ≤ boundary d y + minority (exposed a y) b)
    (hone : ∀ (y : W → Bool) {b}, minority y b = 1 →
      3 ≤ boundary d y ∧ minority (exposed a y) b ≤ 1) :
    SixCuts (extend g d a) := by
  rw [six_iff] at h6 ⊢
  intro f hf
  let x := f ∘ Sum.inl
  let y := f ∘ Sum.inr
  by_cases h : ∀ b, 2 ≤ minority x b
  · exact (h6 _ h).trans (hcost f)
  push_neg at h
  obtain ⟨b,hb⟩ := h
  have hm : 2 ≤ minority x b + minority y b := by
    simpa only [minority,Fintype.sum_sum_type,x,y,Function.comp_apply] using hf b
  rw [inserted_boundary]
  change 6 ≤ residue g x + (differences (oldPins g x) (exposed a y) + boundary d y)
  obtain ⟨h₁,h₂⟩ := compare_ports (oldPins g x) (exposed a y) b
  by_cases h0 : minority x b = 0
  · have he (v) : x v = b := by
      simpa [jump] using (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h0 v (mem_univ _)
    have hz : minority (oldPins g x) b = 0 := by simp [minority,oldPins,he,jump]
    have := hmany (b := b) y (by omega)
    omega
  have h1 : minority x b = 1 := by omega
  have hn : PathSubtour.Nonconstant x := by
    let e : E ⊕ Fin 3 := .inr 0
    by_contra hx
    have he (v) : x v = x (g e).1 := Classical.byContradiction fun hd => hx ⟨_,_,hd⟩
    have hsz : 1 < Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨_,_,hl e⟩⟩
    have h' : minority x b = Fintype.card V * jump (x (g e).1) b := by
      unfold minority
      simp_rw [show ∀ v, jump (x v) b = jump (x (g e).1) b from fun v =>
        congrArg (jump · b) (he v)]
      simp
    unfold jump at h'
    split at h' <;> simp at h' <;> omega
  obtain ⟨hA,hB⟩ := one_pin hs hl h1
  have h4 := hc x hn
  by_cases hk : 2 ≤ minority y b
  · have := hmany y hk
    omega
  obtain ⟨h₃,h₄⟩ := hone (b := b) y (by omega)
  omega

private theorem across_bits (y : Hub → Bool) : exposed across y = y := by
  funext w
  rcases w with ⟨_|_,j⟩ <;> rfl

theorem insert_six (h6 : SixCuts g) (hs : spread g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) :
    SixCuts (extend g corners across) := by
  refine substitution_six h6 hs hl hc (insertion_le g) ?_ ?_
  · intro y b h
    rw [across_bits]
    exact block_lower y h
  intro y b h
  rw [across_bits]
  exact ⟨single_lower y h,h.le⟩

#print axioms substitution_six
#print axioms insert_six

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem second_spread (hs : spread g) : spread (second g) := by
  rintro (v|⟨b,t⟩)
  · obtain ⟨i,hi,_⟩ := hs v
    exact ⟨i,by simp [second,extend,again,side,hi]⟩
  obtain ⟨i,hi⟩ := exists_ne t
  exact ⟨i,by simp [second,extend,again,side,across,hi]⟩

omit [Fintype V] [DecidableEq V] in
theorem substitution_four (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (hcost : ∀ f, boundary g (f ∘ Sum.inl) ≤ boundary (extend g d a) f)
    (hm : ∀ (y : W → Bool) {b}, 1 ≤ minority y b →
      4 ≤ boundary d y + minority (exposed a y) b)
    (f : V ⊕ W → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ boundary (extend g d a) f := by
  let x := f ∘ Sum.inl
  let y := f ∘ Sum.inr
  by_cases h : PathSubtour.Nonconstant x
  · exact (hc x h).trans (hcost f)
  let b := x (g (.inr 0)).1
  have he (v) : x v = b := Classical.byContradiction fun hn => h ⟨v,(g (.inr 0)).1,hn⟩
  have ho : minority (oldPins g x) b = 0 := by simp [minority,oldPins,he,jump]
  have h₁ := (compare_ports (oldPins g x) (exposed a y) b).2
  rw [inserted_boundary]
  change 4 ≤ residue g x + (differences (oldPins g x) (exposed a y) + boundary d y)
  have hu : minority y b ≠ 0 := by
    intro hz
    have hy (w) : y w = b := by
      simpa [jump] using (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz w (mem_univ _)
    have ha (u) : f u = b := by
      cases u
      · exact he _
      exact hy _
    obtain ⟨i,j,hij⟩ := hf
    exact hij ((ha i).trans (ha j).symm)
  have := hm y (b := b) (by omega)
  omega

omit [Fintype V] [DecidableEq V] in
theorem insert_four (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (f : V ⊕ Hub → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ boundary (extend g corners across) f := by
  refine substitution_four hc (insertion_le g) ?_ f hf
  intro y b h
  rw [across_bits]
  by_cases hk : 2 ≤ minority y b
  · exact le_trans (by decide : 4 ≤ 6) (block_lower y hk)
  have := single_lower (b := b) y (by omega)
  omega

#print axioms substitution_four

omit [Fintype V] [DecidableEq V] in
theorem second_four (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (f : V ⊕ Hub → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ boundary (second g) f := by
  apply (insert_four hc f hf).trans
  unfold boundary second
  rw [← Equiv.sum_comp (again E)]
  exact le_rfl

theorem series_six (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (h6 : SixCuts g) (hs : spread g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    SixCuts (series g) := by
  refine insert_six (g := second g) ?_ (second_spread hs) ?_ (second_four hc)
  · intro U hu hv
    apply (insert_six h6 hs hl hc U hu hv).trans
    unfold boundary second
    rw [← Equiv.sum_comp (again E)]
    exact le_rfl
  intro e
  exact extend_loopless hl (h := corners) (by simp [corners]) across (again E e)

#print axioms series_six

end

/-! ## The coloring obstruction persists in simple bipartite quartic expanders -/

section

open Branch

variable {V E : Type} {g : E ⊕ Fin 3 → V × V}

open Layers

variable [Fintype V] [Fintype E]

theorem insert_regular (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ x, q x) :
    ∀ q : V ⊕ Hub → ℕ, (∑ e, (q (extend g corners across e).1 +
      q (extend g corners across e).2)) = 4 * ∑ x, q x := by
  let p (_ : Fin 3) := Sum.elim (fun _ : E => false) shortPin
  have hm (j) : PathSubtour.Nonconstant (ports p j) := ⟨0,1,by change shortPin 0 ≠ shortPin 1; decide⟩
  obtain ⟨r,h⟩ := path_passage hm
  exact h.regular hr

/-- The input may have no good coloring. The output has none.
The two cut properties here concern the graph before deletion of each color. -/
theorem expander_conflict [DecidableEq V] [DecidableEq E] {K : ℕ}
    (hi : Function.Injective (fun e => s((g e).1,(g e).2)))
    (z : V → Bool) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hp : ∀ i, z (g (.inr i)).1 = false) (hs : spread g)
    (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ x, q x)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (h6 : SixCuts g) (he : Expands g K) :
    Function.Injective (fun e => s((series g e).1,(series g e).2)) ∧
    (∃ x : (V ⊕ Hub) ⊕ Hub → Bool, ∀ e, x (series g e).1 ≠ x (series g e).2) ∧
    (∀ q : (V ⊕ Hub) ⊕ Hub → ℕ, (∑ e, (q (series g e).1 + q (series g e).2)) =
      4 * ∑ x, q x) ∧
    (∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (series g) f) ∧
    SixCuts (series g) ∧ Expands (series g) (K+3) ∧
    ∀ k, Proper (series g) k → ¬ WideTriples (series g) k := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  have hc' := insert_four (second_four hc)
  refine ⟨series_simple hi,series_bipartite z hz hp,?_,hc',series_six hc h6 hs hl,
    series_expands he hc',fun _ => series_no_wide⟩
  apply insert_regular (g := second g)
  intro q
  have h := insert_regular hr q
  rw [← Equiv.sum_comp (again E)] at h
  exact h

#print axioms expander_conflict

end

end
end RailBridge.PairRank
