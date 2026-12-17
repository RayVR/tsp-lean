import RealTourExchange
import Mathlib.Data.List.Perm.Basic

namespace RobustTwoOptWitness
open TSPRealTours

variable {V : Type*}

/-- The nominal margin of a four-edge exchange, with endpoint gauge and
individual residual radii, certifies actual strict improvement. -/
theorem robustExchange (actual nominal : V → V → ℝ) (p : V → ℝ)
    (r : V → V → ℝ) (a b x y : V)
    (h : ∀ i j, |actual i j - nominal i j - p i - p j| ≤ r i j)
    (hg : r a b + r x y + r a x + r b y <
      nominal a b + nominal x y - nominal a x - nominal b y) :
    actual a x + actual b y < actual a b + actual x y := by
  have hab := (abs_le.mp (h a b))
  have hxy := (abs_le.mp (h x y))
  have hax := (abs_le.mp (h a x))
  have hby := (abs_le.mp (h b y))
  linarith only [hab.1, hxy.1, hax.2, hby.2, hg]

theorem pathCost_split (d : V → V → ℝ) (a b z : V) (pre post : List V) :
    pathCost d a (pre ++ b :: post) z =
      pathCost d a pre b + pathCost d b post z := by
  induction pre generalizing a with
  | nil => rfl
  | cons v pre ih =>
    simp only [List.cons_append, pathCost, ih, add_assoc]

/-- Reverse the section of the tour between two disjoint edges.
The two removed arcs are `ab` and `xy`; the added arcs are `ax`
and `by`. The rest of the tour is kept, up to reversal. -/
theorem listExchange (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (a b x y : V) (pre post : List V)
    (ht : IsTour a (b :: (pre ++ x :: y :: post)))
    (hg : c a x + c b y < c a b + c x y) :
    IsTour a (x :: (pre.reverse ++ b :: y :: post)) ∧
    pathCost c a (x :: (pre.reverse ++ b :: y :: post)) a <
      pathCost c a (b :: (pre ++ x :: y :: post)) a := by
  have hp : (b :: (pre ++ x :: y :: post)).Perm
      (x :: (pre.reverse ++ b :: y :: post)) := by
    have he : (b :: (pre ++ [x])).reverse = x :: (pre.reverse ++ [b]) := by
      simp
    have hpref := (List.reverse_perm (b :: (pre ++ [x]))).symm
    rw [he] at hpref
    simpa [List.append_assoc] using hpref.append_right (y :: post)
  refine ⟨⟨(hp.nodup_iff).mp ht.1, fun hm => ht.2.1 (hp.mem_iff.mpr hm),
    fun v => (ht.2.2 v).imp_right hp.mem_iff.mp⟩, ?_⟩
  simp only [pathCost, pathCost_split]
  rw [← pathCost_reverse c hs b pre x]
  linarith only [hg]

theorem twoInterior_ne {a b u v : V} {pre post : List V}
    (ht : IsTour a (b :: (pre ++ u :: v :: post))) :
    v ≠ a ∧ v ≠ b ∧ v ≠ u ∧ u ≠ a ∧ u ≠ b := by
  have ha := ht.2.1
  have hb := (List.nodup_cons.mp ht.1).1
  have hpair : (u :: v :: post).Nodup := (List.nodup_cons.mp ht.1).2.of_append_right
  have hp := (List.nodup_cons.mp hpair).1
  simp only [List.mem_cons, List.mem_append, not_or] at ha hb hp
  exact ⟨Ne.symm ha.2.2.2.1, Ne.symm hb.2.2.1, Ne.symm hp.1,
    Ne.symm ha.2.2.1, Ne.symm hb.2.1⟩

/-- If `ab` starts an anchored spanning tour of at least four vertices,
a third vertex `x` has a cyclic neighbor outside `{a,b,x}`.
If both possible exchanges improve whenever such a neighbor is encountered,
one of them produces a strictly cheaper spanning tour. -/
theorem starImprovement (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (a b x z : V) (hxa : x ≠ a) (hxb : x ≠ b)
    (hza : z ≠ a) (hzb : z ≠ b) (hzx : z ≠ x)
    (hgain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      c a x + c b y < c a b + c x y ∧
      c a y + c b x < c a b + c x y)
    (l : List V) (ht : IsTour a (b :: l)) :
    ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a (b :: l) a := by
  have hx : x ∈ l := by
    simpa [hxa, hxb] using ht.2.2 x
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
  cases post with
  | cons y post =>
    obtain ⟨hya, hyb, hyx, _, _⟩ := twoInterior_ne ht
    exact ⟨_, listExchange c hs a b x y pre post ht (hgain y hya hyb hyx).1⟩
  | nil =>
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre, y, rfl⟩
    · have hz := ht.2.2 z
      simp [hza, hzb, hzx] at hz
    · rw [List.concat_eq_append, List.append_assoc] at ht ⊢
      change IsTour a (b :: (pre ++ [y,x])) at ht
      obtain ⟨_, _, h, hya, hyb⟩ := twoInterior_ne (post := []) ht
      have hh : c a y + c b x < c a b + c y x := by
        rw [hs y x]
        exact (hgain y hya hyb h.symm).2
      exact ⟨_, listExchange c hs a b y x pre [] ht hh⟩

theorem robustStarImprovement (actual nominal : V → V → ℝ) (p : V → ℝ)
    (r : V → V → ℝ) (hs : ∀ i j, actual i j = actual j i)
    (a b x z : V) (hxa : x ≠ a) (hxb : x ≠ b)
    (hza : z ≠ a) (hzb : z ≠ b) (hzx : z ≠ x)
    (h : ∀ i j, |actual i j - nominal i j - p i - p j| ≤ r i j)
    (hgain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      (r a b + r x y + r a x + r b y <
        nominal a b + nominal x y - nominal a x - nominal b y) ∧
      (r a b + r y x + r a y + r b x <
        nominal a b + nominal y x - nominal a y - nominal b x))
    (l : List V) (ht : IsTour a (b :: l)) :
    ∃ l', IsTour a l' ∧ pathCost actual a l' a < pathCost actual a (b :: l) a := by
  apply starImprovement actual hs a b x z hxa hxb hza hzb hzx _ l ht
  intro y hya hyb hyx
  obtain ⟨h1, h2⟩ := hgain y hya hyb hyx
  exact ⟨robustExchange actual nominal p r a b x y h h1,
    (hs y x) ▸ robustExchange actual nominal p r a b y x h h2⟩

/-- In the complete weighted graph, either orientation of every tour using
the marked edge is strictly improvable when the nominal margins exceed 4ε. -/
theorem uniformStarExcludes (actual nominal : V → V → ℝ) (p : V → ℝ)
    (ε : ℝ) (hs : ∀ i j, actual i j = actual j i)
    (a b x z : V) (hxa : x ≠ a) (hxb : x ≠ b)
    (hza : z ≠ a) (hzb : z ≠ b) (hzx : z ≠ x)
    (h : ∀ i j, |actual i j - nominal i j - p i - p j| ≤ ε)
    (hgain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      (4 * ε < nominal a b + nominal x y - nominal a x - nominal b y) ∧
      (4 * ε < nominal a b + nominal y x - nominal a y - nominal b x))
    (l : List V) (ht : IsTour a l)
    (he : l.head? = some b ∨ l.getLast? = some b) :
    ∃ l', IsTour a l' ∧ pathCost actual a l' a < pathCost actual a l a := by
  have witness (m : List V) (hm : IsTour a m) (hf : m.head? = some b) :
      ∃ m', IsTour a m' ∧ pathCost actual a m' a < pathCost actual a m a := by
    obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hf
    refine robustStarImprovement actual nominal p (fun _ _ => ε) hs
      a b x z hxa hxb hza hzb hzx h ?_ tail hm
    intro y hya hyb hyx
    obtain ⟨h1,h2⟩ := hgain y hya hyb hyx
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  rcases he with he | he
  · exact witness l ht he
  · have htr : IsTour a l.reverse := by
      simpa only [IsTour, List.nodup_reverse, List.mem_reverse] using ht
    rw [pathCost_reverse actual hs]
    exact witness l.reverse htr (List.head?_reverse.trans he)

abbrev City := Fin 5

/-- Distance table for (-3,0), (3,0), (0,0), (0,4), (0,-4). -/
def cost (x y : City) : ℕ :=
  ![![0,6,3,5,5],![6,0,3,5,5],![3,3,0,4,4],![5,5,4,0,8],![5,5,4,8,0]] x y

def tourCost : City → List City → ℕ
  | x, [] => cost x 0
  | x, y :: ys => cost x y + tourCost y ys

def forced (l : List City) : Bool := l.head? == some 1 || l.getLast? == some 1

def others : List City := [1,2,3,4]

def passes (l : List City) : Bool :=
  decide ((if forced l then 24 else 22) ≤ tourCost 0 l)

theorem fiveCityBounds {l : List City} (hl : l.Perm others) :
    (if forced l then 24 else 22) ≤ tourCost 0 l := by
  have hc : others.permutations'.all passes = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc l (List.mem_permutations'.mpr hl))

theorem fiveCityExact :
    (∃ l : List City, l.Perm others ∧ forced l = true ∧ tourCost 0 l = 24) ∧
    (∃ l : List City, l.Perm others ∧ forced l = false ∧ tourCost 0 l = 22) := by
  refine ⟨⟨[1,3,2,4], ?_, ?_, ?_⟩, ⟨[2,3,1,4], ?_, ?_, ?_⟩⟩ <;> decide +kernel

theorem fiveCityLocalMargin :
    ∀ y : City, y ≠ 0 → y ≠ 1 → y ≠ 2 →
    cost 0 1 + cost 2 y = cost 0 2 + cost 1 y + 2 ∧
    cost 0 1 + cost 2 y = cost 0 y + cost 1 2 + 2 := by decide +kernel

def coordX (i : City) : ℤ := ![-3,3,0,0,0] i
def coordY (i : City) : ℤ := ![0,0,0,4,-4] i

theorem fiveCityCoordinateSquares :
    ∀ i j : City, ((cost i j : ℕ) : ℤ)^2 =
      (coordX i - coordX j)^2 + (coordY i - coordY j)^2 := by decide +kernel

/-- The integer planar instance witnesses the general certificate:
any symmetric perturbation with ε < 1/2, modulo vertex potentials,
strictly excludes edge 0--1 from every optimum. -/
theorem fiveCityPerturbed (actual : City → City → ℝ) (p : City → ℝ) (ε : ℝ)
    (hs : ∀ i j, actual i j = actual j i) (he : ε < 1/2)
    (h : ∀ i j, |actual i j - (cost i j : ℝ) - p i - p j| ≤ ε)
    (l : List City) (hl : IsTour (0 : City) l) (hf : forced l = true) :
    ∃ l', IsTour (0 : City) l' ∧
      pathCost actual 0 l' 0 < pathCost actual 0 l 0 := by
  have sym : ∀ i j : City, cost i j = cost j i := by decide +kernel
  refine uniformStarExcludes actual (fun i j => (cost i j : ℝ)) p ε hs
    0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h ?_ l hl ?_
  · intro y hy0 hy1 hy2
    obtain ⟨h1,h2⟩ := fiveCityLocalMargin y hy0 hy1 hy2
    have h1r : (cost 0 1 : ℝ) + (cost 2 y : ℝ) =
        (cost 0 2 : ℝ) + (cost 1 y : ℝ) + 2 := by exact_mod_cast h1
    have h2r : (cost 0 1 : ℝ) + (cost y 2 : ℝ) =
        (cost 0 y : ℝ) + (cost 1 2 : ℝ) + 2 := by
      rw [sym y 2]
      exact_mod_cast h2
    exact ⟨by linarith only [h1r, he], by linarith only [h2r, he]⟩
  · simpa [forced] using hf

#print axioms robustExchange
#print axioms listExchange
#print axioms starImprovement
#print axioms robustStarImprovement
#print axioms uniformStarExcludes
#print axioms fiveCityCoordinateSquares
#print axioms fiveCityBounds
#print axioms fiveCityExact
#print axioms fiveCityLocalMargin
#print axioms fiveCityPerturbed

end RobustTwoOptWitness
