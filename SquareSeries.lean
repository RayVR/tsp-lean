import SquareQuotient
import SquarePartners

/-!
# The two-edge cuts of the row graph

Contract all unit edges and the selected row edges. Each square gives one graph edge.
The new cuts correspond to cuts constant on the contracted edges.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}

theorem Along.different {c : Bool × Bool → Bool} {d : Bool} (h : Along c d) :
    c (false,false) ≠ c (true,true) := by
  obtain ⟨t,ht⟩ := h
  cases d <;> cases t <;> simp [ht,axis]

theorem Along.same {c : Bool × Bool → Bool} {d : Bool} (h : Along c d)
    (p q : Bool × Bool) (he : axis d p = axis d q) : c p = c q := by
  obtain ⟨t,ht⟩ := h
  rw [ht,ht,he]

theorem Rows.along {a : I → Bool} {f : V → Bool} (h : Rows v x a f) {i : I}
    (hi : view v f i (false,false) ≠ view v f i (true,true)) :
    Along (view v f i) (a i) := by
  refine ⟨view v f i (false,false), fun p => ?_⟩
  cases hp : axis (a i) p
  · rw [h.2 i p (false,false) (by rw [hp]; simp [axis])]
    simp
  rw [h.2 i p (true,true) (by rw [hp]; simp [axis])]
  cases he : view v f i (false,false) <;> cases hf : view v f i (true,true) <;>
    simp [he,hf] at hi ⊢

variable [Fintype I] [DecidableEq I]

def Series (v : I × Bool × Bool → V) (x : V → V → ℝ) (a : I → Bool) (i j : I) : Prop :=
  i ≠ j ∧ ∃ f, Rows v x a f ∧
    (univ.filter fun k => view v f k (false,false) ≠ view v f k (true,true)) = {i,j}

def SeriesClasses (v : I × Bool × Bool → V) (x : V → V → ℝ) (a : I → Bool) : Prop :=
  ∀ i, ∃ j k, j ≠ k ∧ Series v x a i j ∧ Series v x a i k

variable [Fintype V] [DecidableEq V]

theorem Point.series_iff (h : Point v x) {a : I → Bool} {i j : I} :
    Series v x a i j ↔ Pair v x i j (a i) (a j) := by
  constructor
  · rintro ⟨hij,f,hr,he⟩
    have hd (k : I) (hk : k ∈ ({i,j} : Finset I)) : Along (view v f k) (a k) := by
      rw [← he] at hk
      exact hr.along (mem_filter.mp hk).2
    exact ⟨hij,f,by rw [h.row_price hr,he]; simp [hij],hd i (by simp),hd j (by simp)⟩
  rintro ⟨hij,f,hf,hi,hj⟩
  have hc := fun (k : I) (hne : k ≠ i) (hnj : k ≠ j) =>
    h.constant_of_pair hij hf hi hj hne hnj
  refine ⟨hij,f,⟨h.unit_of_pair hij hf hi hj,?_⟩,?_⟩
  · intro k
    by_cases hki : k = i
    · subst k
      exact hi.same
    by_cases hkj : k = j
    · subst k
      exact hj.same
    exact fun p q _ => hc k hki hkj p q
  ext k
  by_cases hki : k = i
  · subst k
    simp [hi.different]
  by_cases hkj : k = j
  · subst k
    simp [hj.different]
  simp [hki,hkj,hc k hki hkj (false,false) (true,true)]

omit [DecidableEq I] in
theorem Point.min_row_cut (h : Point v x) {a : I → Bool} {f : V → Bool}
    (hr : Rows v x a f) (hf : PathSubtour.Nonconstant f) :
    2 ≤ (univ.filter fun i => view v f i (false,false) ≠ view v f i (true,true)).card := by
  have hp := h.price_ge hf
  rw [h.row_price hr] at hp
  exact_mod_cast hp

/-- The directions of the rows are unique when each class has three or more members. -/
theorem Point.two_iff_series (h : Point v x) :
    TwoPartners v x ↔ ∃! a, SeriesClasses v x a := by
  constructor
  · intro ht
    obtain ⟨a,ha⟩ := h.common_axes ht
    have hrel (i j : I) (hp : Partner v x i j) : Series v x a i j := by
      obtain ⟨d,e,hp⟩ := hp
      obtain ⟨rfl,rfl⟩ := ha i j d e hp
      exact h.series_iff.mpr hp
    refine ⟨a,?_,?_⟩
    · intro i
      obtain ⟨j,k,hjk,hj,hk⟩ := ht i
      exact ⟨j,k,hjk,hrel i j hj,hrel i k hk⟩
    intro b hb
    funext i
    obtain ⟨j,_,_,hj,_⟩ := hb i
    exact (ha _ _ _ _ (h.series_iff.mp hj)).1
  rintro ⟨a,ha,_⟩ i
  obtain ⟨j,k,hjk,hj,hk⟩ := ha i
  exact ⟨j,k,hjk,⟨_,_,h.series_iff.mp hj⟩,⟨_,_,h.series_iff.mp hk⟩⟩

#print axioms Point.min_row_cut
#print axioms Point.two_iff_series

end
end SquareAxes
