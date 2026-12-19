import SquareSplice

/-!
# Three selected members in each series class

Each class has a representative and two other members.
A shore away from the root selects a row at each other square.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

variable [Fintype I] [DecidableEq I] [Fintype V]

structure Selection (v : I × Bool × Bool → V) (x : V → V → ℝ) (a : I → Bool) where
  r : I → I
  b : I → I
  c : I → I
  same : ∀ {i j}, Partner v x i j → r i = r j
  rep : ∀ {i}, r i ≠ i → Series v x a (r i) i
  diff : ∀ i, b i ≠ c i
  left : ∀ i, Series v x a i (b i)
  right : ∀ i, Series v x a i (c i)
  root : V
  shore : I → V → Bool
  opt : I → Bool
  rows : ∀ i, Rows v x a (shore i)
  away : ∀ i, shore i root = false
  ends : ∀ {i}, r i ≠ i → ∀ l, Crosses v (shore i) l ↔ l = r i ∨ l = i
  inside : ∀ {i}, r i ≠ i → shore i (tip v a i (opt i) false) = true
  outside : ∀ {i}, r i ≠ i → shore i (tip v a i (!(opt i)) false) = false

def Selection.repair (L : Selection v x a) (z : Bool) (i : I) : Bool :=
  decide (i = if z then L.b (L.r i) else L.c (L.r i))

variable [DecidableEq V]

theorem Selection.series_same (L : Selection v x a) (h : Point v x) {i j : I}
    (hs : Series v x a i j) : L.r i = L.r j :=
  L.same ⟨_,_,h.series_iff.mp hs⟩

theorem Selection.fixed (L : Selection v x a) (h : Point v x) (i : I) :
    L.r (L.r i) = L.r i := by
  by_cases hr : L.r i = i
  · exact congrArg L.r hr
  exact L.series_same h (L.rep hr)

theorem Selection.repaired (L : Selection v x a) (h : Point v x) (z : Bool) (i : I) :
    ∃ j, L.r i = L.r j ∧ L.repair z j = true := by
  let k := L.r i
  let j := if z then L.b k else L.c k
  have he : L.r j = k := by
    suffices hs : Series v x a k j from (L.series_same h hs).symm.trans (L.fixed h i)
    cases z
    · exact L.right k
    · exact L.left k
  exact ⟨j,he.symm,by simp [repair,he,j]⟩

private theorem select_reps (h : Point v x) (ha : SeriesClasses v x a) :
    ∃ r : I → I, (∀ i j, Partner v x i j → r i = r j) ∧
      ∀ i, r i ≠ i → Series v x a (r i) i := by
  let S : I → Set I := fun i => {j | j = i ∨ Partner v x j i}
  have hn (i) : (S i).Nonempty := ⟨i,Or.inl rfl⟩
  let r (i) := (hn i).choose
  refine ⟨r,?_,?_⟩
  · have hs (i j : I) (hp : Partner v x i j) : S i ⊆ S j := by
      intro k hk
      rcases hk with rfl | hk
      · exact Or.inr hp
      by_cases he : k = j
      · exact Or.inl he
      exact Or.inr (h.partner_trans he hk hp)
    intro i j hp
    have he := Set.Subset.antisymm (hs i j hp) (hs j i hp.swap)
    have hc (A B : Set I) (hA : A.Nonempty) (hB : B.Nonempty) (e : A = B) :
        hA.choose = hB.choose := by subst B; rfl
    exact hc _ _ (hn i) (hn j) he
  intro i hi
  have hp : Partner v x (r i) i := Or.resolve_left (show r i = i ∨ Partner v x (r i) i from
    (hn i).choose_spec) hi
  have ht : TwoPartners v x := by
    intro k
    obtain ⟨j,l,hjl,hj,hl⟩ := ha k
    exact ⟨j,l,hjl,⟨_,_,h.series_iff.mp hj⟩,⟨_,_,h.series_iff.mp hl⟩⟩
  obtain ⟨d,hd⟩ := h.common_axes ht
  have he : a = d := by
    funext k
    obtain ⟨j,_,_,hj,_⟩ := ha k
    exact (hd _ _ _ _ (h.series_iff.mp hj)).1
  subst d
  obtain ⟨b,c,hp⟩ := hp
  obtain ⟨rfl,rfl⟩ := hd _ _ _ _ hp
  exact h.series_iff.mpr hp

theorem Point.selection (h : Point v x) (ha : SeriesClasses v x a) (u : V) :
    Nonempty (Selection v x a) := by
  obtain ⟨r,hs,hr⟩ := select_reps h ha
  choose b c hd hb hc using ha
  have hf (i : I) : ∃ (g : V → Bool) (s : Bool), Rows v x a g ∧ g u = false ∧
      (r i ≠ i → ∀ l, Crosses v g l ↔ l = r i ∨ l = i) ∧
      (r i ≠ i → g (tip v a i s false) = true) ∧
      (r i ≠ i → g (tip v a i (!s) false) = false) := by
    by_cases he : r i = i
    · exact ⟨fun _ => false,false,⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩,rfl,
        fun hn => (hn he).elim,fun hn => (hn he).elim,fun hn => (hn he).elim⟩
    obtain ⟨g,hg,h0,hl⟩ := (hr i he).shore u
    obtain ⟨s,hi,ho⟩ := hg.inside ((hl i).mpr (.inr rfl))
    exact ⟨g,s,hg,h0,fun _ => hl,fun _ => hi,fun _ => ho⟩
  choose g s hg hu he hi ho using hf
  exact ⟨⟨r,b,c,fun {i j} => hs i j,fun {i} => hr i,hd,hb,hc,u,g,s,hg,hu,
    fun {i} => he i,fun {i} => hi i,fun {i} => ho i⟩⟩

#print axioms Point.selection

end
end SquareAxes
