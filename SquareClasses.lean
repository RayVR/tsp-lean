import SquareSplice

/-!
# Representatives of the series classes

Two distinct partners at the representative give two choices for a repair.
Equal indices omit the repair in a class with a different connection.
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
  left : ∀ i, b i ≠ c i → Series v x a i (b i)
  right : ∀ i, b i ≠ c i → Series v x a i (c i)
  root : V
  shore : I → V → Bool
  opt : I → Bool
  rows : ∀ i, Rows v x a (shore i)
  away : ∀ i, shore i root = false
  ends : ∀ {i}, r i ≠ i → ∀ l, Crosses v (shore i) l ↔ l = r i ∨ l = i
  inside : ∀ {i}, r i ≠ i → shore i (tip v a i (opt i) false) = true
  outside : ∀ {i}, r i ≠ i → shore i (tip v a i (!(opt i)) false) = false

def Selection.repair (L : Selection v x a) (z : Bool) (i : I) : Bool :=
  decide (L.b (L.r i) ≠ L.c (L.r i) ∧ i = if z then L.b (L.r i) else L.c (L.r i))

variable [DecidableEq V]

theorem Selection.series_same (L : Selection v x a) (h : Frame v x) {i j : I}
    (hs : Series v x a i j) : L.r i = L.r j :=
  L.same ⟨_,_,h.series_iff.mp hs⟩

theorem Selection.fixed (L : Selection v x a) (h : Frame v x) (i : I) :
    L.r (L.r i) = L.r i := by
  by_cases hr : L.r i = i
  · exact congrArg L.r hr
  exact L.series_same h (L.rep hr)

theorem Selection.repaired (L : Selection v x a) (h : Frame v x) (z : Bool) (i : I)
    (hd : L.b (L.r i) ≠ L.c (L.r i)) :
    ∃ j, L.r i = L.r j ∧ L.repair z j = true := by
  let k := L.r i
  let j := if z then L.b k else L.c k
  have he : L.r j = k := by
    suffices hs : Series v x a k j from (L.series_same h hs).symm.trans (L.fixed h i)
    cases z
    · exact L.right k hd
    · exact L.left k hd
  exact ⟨j,he.symm,by simp [repair,he,j,k,hd]⟩

theorem Frame.select (h : Frame v x) (u : V)
    (hd : ∀ i j d e, Pair v x i j d e → d = a i ∧ e = a j)
    (P : I → Prop) (hp : ∀ i, ∃ j, (j = i ∨ Partner v x j i) ∧ P j)
    (b c : I → I)
    (hb : ∀ i, b i ≠ c i → Series v x a i (b i))
    (hc : ∀ i, b i ≠ c i → Series v x a i (c i)) :
    ∃ L : Selection v x a, L.root = u ∧ (∀ i, P (L.r i)) ∧ L.b = b ∧ L.c = c := by
  let S : I → Set I := fun i => {j | (j = i ∨ Partner v x j i) ∧ P j}
  have hn (i : I) : (S i).Nonempty := hp i
  let r (i) := (hn i).choose
  have hs (i j : I) (hij : Partner v x i j) : r i = r j := by
    have sub (y z : I) (hyz : Partner v x y z) : S y ⊆ S z := by
      rintro k ⟨hk,hk'⟩
      refine ⟨?_,hk'⟩
      rcases hk with rfl | hk
      · exact .inr hyz
      by_cases he : k = z
      · exact .inl he
      exact .inr (h.partner_trans he hk hyz)
    have eq := Set.Subset.antisymm (sub i j hij) (sub j i hij.swap)
    have hh (A B : Set I) (hA : A.Nonempty) (hB : B.Nonempty) (e : A = B) :
        hA.choose = hB.choose := by subst B; rfl
    exact hh _ _ (hn i) (hn j) eq
  have hr (i : I) (hi : r i ≠ i) : Series v x a (r i) i := by
    have he : (r i = i ∨ Partner v x (r i) i) ∧ P (r i) := (hn i).choose_spec
    obtain ⟨d,e,he⟩ := he.1.resolve_left hi
    obtain ⟨rfl,rfl⟩ := hd _ _ _ _ he
    exact h.series_iff.mpr he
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
  exact ⟨⟨r,b,c,fun {i j} => hs i j,fun {i} => hr i,hb,hc,u,g,s,hg,hu,
    fun {i} => he i,fun {i} => hi i,fun {i} => ho i⟩,
    rfl,fun i => ((hn i).choose_spec).2,rfl,rfl⟩

theorem Point.selection (h : Point v x) (ha : SeriesClasses v x a) (u : V) :
    ∃ L : Selection v x a, ∀ i, L.b i ≠ L.c i := by
  have ht : TwoPartners v x := by
    intro k
    obtain ⟨j,l,hjl,hj,hl⟩ := ha k
    exact ⟨j,l,hjl,⟨_,_,h.series_iff.mp hj⟩,⟨_,_,h.series_iff.mp hl⟩⟩
  obtain ⟨d,hD⟩ := h.common_axes ht
  have he : a = d := by
    funext k
    obtain ⟨j,_,_,hj,_⟩ := ha k
    exact (hD _ _ _ _ (h.series_iff.mp hj)).1
  subst d
  choose b c hd hb hc using ha
  obtain ⟨L,_,_,rfl,rfl⟩ := h.select u hD (fun _ => True)
    (fun i => ⟨i,.inl rfl,trivial⟩) b c (fun i _ => hb i) (fun i _ => hc i)
  exact ⟨L,hd⟩

#print axioms Point.selection

end
end SquareAxes
