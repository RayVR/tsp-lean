import ForkTriangle
import CompareBalance
import MarkTriangle
import MarkForest
import RankSwap

/-!
# Simultaneous agreement at a first failure

One root test fails at fixed prices. For every other vertex, at least two pairings
of its arms permit the following comparison. The smaller graph passes the same
root test. In every triple that passes, the two new edges agree in color
in at least two rows. In these rows, the color and the edges below a price threshold
connect the two inner ends after root deletion.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- Exchange arm one with arm `j`. For `j ≠ 0`, arm zero stays in its position. -/
def rerank (j : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap 1 j

/-- A permutation preserves the four arms and their endpoints. -/
theorem Arms.reindex (h : Arms g v p a) (π : Equiv.Perm (Fin 4)) :
    Arms g v (p ∘ π) (a ∘ π) where
  distinct := h.distinct.comp π.injective
  image := by
    rw [← h.image, ← Finset.image_image, Finset.image_univ_of_surjective π.surjective]
  simple := h.simple.comp π.injective
  ends := fun i => h.ends (π i)

theorem rerank_fix {j : Fin 4} (hj : j ≠ 0) : rerank j 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) hj.symm

omit [DecidableEq V] in
/-- If only arm zero can go to `u`, the same is true after the exchange. -/
theorem rerank_root {u : Rest v} (hu : ∀ i, a i = u → i = 0)
    {j : Fin 4} (hj : j ≠ 0) : ∀ i, (a ∘ rerank j) i = u → i = 0 := by
  intro i hi
  have h0 : rerank j i = 0 := hu (rerank j i) hi
  exact (rerank j).injective (h0.trans (rerank_fix hj).symm)

/-- The least arm price is a minimum, thus the exchange does not change it. -/
theorem rerank_least (u : Rest v) (w : Fin 4 → ℝ) {j : Fin 4} (hj : j ≠ 0) :
    leastArm (a ∘ rerank j) u (w ∘ rerank j) = leastArm a u w := by
  have hc : ∀ k : Fin 4, k ≠ 0 → k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have e0 : rerank j 0 = 0 := rerank_fix hj
  obtain rfl | rfl | rfl := hc j hj
  · simp [leastArm, rerank]
  · have e1 : rerank 2 1 = 2 := Equiv.swap_apply_left 1 2
    have e2 : rerank 2 2 = 1 := Equiv.swap_apply_right 1 2
    have e3 : rerank 2 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp only [leastArm, Function.comp_apply, e0, e1, e2, e3]
    simp only [min_assoc, min_left_comm, min_comm]
  · have e1 : rerank 3 1 = 3 := Equiv.swap_apply_left 1 3
    have e2 : rerank 3 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have e3 : rerank 3 3 = 1 := Equiv.swap_apply_right 1 3
    simp only [leastArm, Function.comp_apply, e0, e1, e2, e3]
    simp only [min_assoc, min_left_comm, min_comm]

/-- A cost that is a function of the state stays such a function after the exchange.
The state map of the exchange is the exchange, and the exchange is an involution. -/
theorem Arms.rerank_cost (h : Arms g v p a) {z : Fin 4 → ℝ}
    {C : (E → Bool) → ℝ}
    (hz : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C y = z (cutState (y ∘ p)))
    {j : Fin 4} (hj : j ≠ 0) (y : E → Bool) (hy : Even (∑ e ∈ star g v, (y e).toNat)) :
    C y = (z ∘ rerank j) (cutState (y ∘ (p ∘ rerank j))) := by
  have hC := hz y hy
  rw [← h.image, Finset.sum_image (fun _ _ _ _ hh => h.distinct hh)] at hy
  have F : ∀ k : Fin 4, k ≠ 0 → ∀ s, permState (rerank k) s = rerank k s := by
    unfold permState pattern cutState rerank
    decide
  have hs : rerank j (cutState (y ∘ p)) = cutState ((y ∘ p) ∘ rerank j) :=
    (F j hj _).symm.trans (permState_eq (rerank j) (y ∘ p) hy)
  rw [hC]
  show z (cutState (y ∘ p)) = z (rerank j (cutState ((y ∘ p) ∘ rerank j)))
  rw [← hs]
  exact congrArg z (Equiv.swap_apply_self 1 j _).symm

end

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {w : E → ℝ} {C : V → (E → Bool) → ℝ}
    {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

open scoped Classical

/-- The three terms have positive sum. One high term and two low terms do not suffice. -/
private theorem agree_two {P : Fin 3 → Prop} [DecidablePred P] {A B S : ℝ}
    (hpos : 0 < ∑ k, ((if P k then A else B) - S)) (hA : S < A)
    (hAB : A + 2 * B ≤ 3 * S) :
    2 ≤ (univ.filter P).card := by
  rw [Fin.sum_univ_three] at hpos
  rw [Finset.card_filter, Fin.sum_univ_three]
  split_ifs at hpos ⊢ <;> first | omega | (exfalso; linarith)

/-- For each split `j`, a test triple of the smaller graph exists, and each test
triple has a positive total excess in the prices of the original vertex. -/
private theorem Arms.split_gap (h : Arms g v p a) {n : ℕ} (ih : AtomicPrices n)
    (h4 : 4 ≤ Fintype.card V) (hn : Fintype.card V ≤ n + 1)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (u : Rest v) (hfirst : ∀ i, a i = u → i = 0)
    {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u.val)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ t, StarPrice (star g t) (C t)) (hu : C u.val = fun _ => 0)
    {s : Fin 4} (hb : blocked g u.val r w C s) {z : Fin 4 → ℝ}
    (hzv : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = z (cutState (y ∘ p)))
    {j : Fin 4} (hj : j ≠ 0) :
    (∃ i x H, smallTest g (p ∘ rerank j) (a ∘ rerank j) u r w C s i x H) ∧
      ∀ i x H, smallTest g (p ∘ rerank j) (a ∘ rerank j) u r w C s i x H →
        ∀ t d : ℝ, z j ≤ d → z 0 + 6 * leastArm a u (w ∘ p) ≤ d + 6 * t →
        0 < ∑ k, ((if SameColorConnected g (p ∘ rerank j) (a ∘ rerank j) u w t (x k)
          then z 0 + 6 * leastArm a u (w ∘ p) else d) -
            spare (a ∘ rerank j) u (w ∘ (p ∘ rerank j))) := by
  refine ⟨(h.reindex (rerank j)).small_exists ih h4 hn hg hl h6 u hr hi hw hC hu s, ?_⟩
  intro i x H ht
  have hgap := (h.reindex (rerank j)).small_gap hl u (rerank_root hfirst hj) hb hw
    (z := z ∘ rerank j) (h.rerank_cost hzv hj) ht
  have h0 : (z ∘ rerank j) 0 = z 0 := by
    rw [Function.comp_apply, rerank_fix hj]
  have h1 : (z ∘ rerank j) 1 = z j := by
    simp [rerank]
  have hm : leastArm (a ∘ rerank j) u (w ∘ (p ∘ rerank j)) = leastArm a u (w ∘ p) :=
    rerank_least (a := a) u (w ∘ p) hj
  rw [h0, h1, hm] at hgap
  exact hgap

/-- For any numbering with the root first, a passing triple needs two agreements with a connection. -/
theorem Arms.forced_agreement (h : Arms g v p a) {n : ℕ} (ih : AtomicPrices n)
    (h4 : 4 ≤ Fintype.card V) (hn : Fintype.card V ≤ n + 1)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (u : Rest v) (hfirst : ∀ i, a i = u → i = 0)
    {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u.val)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ t, StarPrice (star g t) (C t)) (hu : C u.val = fun _ => 0)
    {s : Fin 4} (hb : blocked g u.val r w C s) {z : Fin 4 → ℝ} (hz : PriceBound z)
    (hzv : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = z (cutState (y ∘ p))) :
    -4 * leastArm a u (w ∘ p) < z 0 ∧
    ∀ j : Fin 4, j ≠ 0 → z 0 + 2 * z j ≤ 0 →
      let T := smallTest g (p ∘ rerank j) (a ∘ rerank j) u r w C s
      spare (a ∘ rerank j) u (w ∘ (p ∘ rerank j)) < z 0 + 6 * leastArm a u (w ∘ p) ∧
      (∃ i x H, T i x H) ∧ ∀ i x H, T i x H →
        let gap := z 0 + 6 * leastArm a u (w ∘ p) - spare (a ∘ rerank j) u (w ∘ (p ∘ rerank j))
        2 ≤ (univ.filter fun k => SameColorConnected g (p ∘ rerank j) (a ∘ rerank j)
          u w (gap / 4) (x k)).card := by
  have hwp : ∀ i, 0 ≤ (w ∘ p) i := fun i => hw (p i)
  have hm : 0 ≤ leastArm a u (w ∘ p) := by
    unfold leastArm
    split_ifs <;>
      first
        | exact le_min (hwp 1) (le_min (hwp 2) (hwp 3))
        | exact le_min (le_min (hwp 0) (hwp 1)) (le_min (hwp 2) (hwp 3))
  have hsp : ∀ j : Fin 4, j ≠ 0 →
      2 * leastArm a u (w ∘ p) ≤ spare (a ∘ rerank j) u (w ∘ (p ∘ rerank j)) := by
    intro j hj
    have h2 : 2 * leastArm (a ∘ rerank j) u (w ∘ (p ∘ rerank j)) ≤
        spare (a ∘ rerank j) u (w ∘ (p ∘ rerank j)) :=
      spare_min fun i => hw ((p ∘ rerank j) i)
    have h3 : leastArm (a ∘ rerank j) u (w ∘ (p ∘ rerank j)) = leastArm a u (w ∘ p) :=
      rerank_least (a := a) u (w ∘ p) hj
    rw [h3] at h2
    exact h2
  have hstep : ∀ j : Fin 4, j ≠ 0 →
      z j ≤ spare (a ∘ rerank j) u (w ∘ (p ∘ rerank j)) →
      spare (a ∘ rerank j) u (w ∘ (p ∘ rerank j)) < z 0 + 6 * leastArm a u (w ∘ p) := by
    intro j hj hle
    obtain ⟨⟨i, x, H, ht⟩, hgap⟩ :=
      Arms.split_gap h ih h4 hn hg hl h6 u hfirst hr hi hw hC hu hb hzv hj
    let L := spare (a ∘ rerank j) u (w ∘ (p ∘ rerank j))
    apply lt_of_not_ge
    intro hnle
    have hp := hgap i x H ht 0 L hle (by simpa only [mul_zero, add_zero] using hnle)
    refine (not_lt.mpr (Finset.sum_nonpos fun k _ => ?_)) hp
    apply sub_nonpos.mpr
    split
    · exact hnle
    · exact le_rfl
  obtain ⟨j0, hj0, hz0⟩ : ∃ j : Fin 4, j ≠ 0 ∧ z j ≤ 0 := by
    rcases le_or_gt (z 1) 0 with h1|h1
    · exact ⟨1, by decide, h1⟩
    rcases le_or_gt (z 2) 0 with h2|h2
    · exact ⟨2, by decide, h2⟩
    exact ⟨3, by decide, by linarith [hz.1]⟩
  have hbase := hstep j0 hj0 (by linarith [hsp j0 hj0])
  have hfour : -4 * leastArm a u (w ∘ p) < z 0 := by
    linarith [hsp j0 hj0]
  refine ⟨hfour, ?_⟩
  intro j hj hzj
  have hlt := hstep j hj (by linarith [hsp j hj])
  obtain ⟨hex, hgap⟩ :=
    Arms.split_gap h ih h4 hn hg hl h6 u hfirst hr hi hw hC hu hb hzv hj
  refine ⟨hlt, hex, ?_⟩
  intro i x H ht
  let A := z 0 + 6 * leastArm a u (w ∘ p)
  let L := spare (a ∘ rerank j) u (w ∘ (p ∘ rerank j))
  have hlow : z j ≤ (3 * L - A) / 2 := by
    dsimp only [L,A]
    linarith [hsp j hj]
  have hp := hgap i x H ht ((A - L) / 4) ((3 * L - A) / 2) hlow
    (by dsimp only [A]; linarith)
  exact agree_two hp hlt (by dsimp only [L,A]; linarith)

end

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

open scoped Classical in
/-- For each eligible pairing, every passing triple needs at least two
agreements with a connection. The same prices give a lower bound for the
cost of every triple at each nonnegative comparison price. -/
def ForcedPairs (g : E → V × V) (u : V) (r : Fin 4 → E) (w : E → ℝ)
    (C : V → (E → Bool) → ℝ) (s : Fin 4) : Prop :=
  ∀ v : V, ∀ hv : v ≠ u,
      let t : Rest v := ⟨u,Ne.symm hv⟩
      ∃ (p : Fin 4 → E) (a : Fin 4 → Rest v) (z : Fin 4 → ℝ),
        Arms g v p a ∧ (∀ i, a i = t → i = 0) ∧ PriceBound z ∧
        (∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = z (cutState (y ∘ p))) ∧
        -4 * leastArm a t (w ∘ p) < z 0 ∧
        2 ≤ (univ.filter fun j => j ≠ 0 ∧ z 0 + 2 * z j ≤ 0).card ∧
        ∀ j : Fin 4, j ≠ 0 → z 0 + 2 * z j ≤ 0 →
          let q := p ∘ rerank j
          let b := a ∘ rerank j
          let T := smallTest g q b t r w C s
          let A := z 0 + 6 * leastArm a t (w ∘ p) - spare b t (w ∘ q)
          let B := spare b t (w ∘ q) - z j
          RootedPrices (smooth g b) t ∧ 0 < A ∧ A ≤ 2*B ∧ (∃ i x H, T i x H) ∧
          (∀ i x H, T i x H →
            2 ≤ (univ.filter fun k => SameColorConnected g q b t w (A / 4) (x k)).card) ∧
          ∀ i x H, testRows (smooth g b) t (collapse g v q ∘ r) s i x H →
          ∀ l : ℝ, 0 ≤ l → 3 * min (2*l - A) (B - l) <
            ∑ k, (rowExcess (jointCost g b t w q) (carry g v q C) (x k) (H k) +
              l * (2 - 3 * diff (x k (.inl false)) (x k (.inl true))))

/-- The same failed test constrains all nonroot vertices and all eligible pairings.
The numbering at each vertex puts the edge to the root first if that edge exists. -/
theorem simultaneous_failure {n : ℕ} (ih : AtomicPrices n)
    (h4 : 4 ≤ Fintype.card V) (hn : Fintype.card V ≤ n + 1)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    {u : V} {w : E → ℝ} (hw : ∀ d, 0 ≤ w d)
    {C : V → (E → Bool) → ℝ} (hC : ∀ v, StarPrice (star g v) (C v))
    (hu : C u = (fun _ => 0)) {r : Fin 4 → E} (hr : Function.Injective r)
    (hi : univ.image r = star g u) {s : Fin 4} (hb : blocked g u r w C s) :
    ForcedPairs g u r w C s := by
  intro v hv t
  -- Number the arms of v.
  obtain ⟨p0,hp0,he0⟩ := number_star _ (hg.degree v)
  obtain ⟨a0,harms0⟩ := arms_of_simple (SixCuts.simple hg h6 h4) hp0 he0
  -- If the root is a neighbor, move its arm to position zero.
  have hex : ∃ (p : Fin 4 → E) (a : Fin 4 → Rest v),
      Arms g v p a ∧ ∀ i, a i = t → i = 0 := by
    by_cases hk : ∃ k, a0 k = t
    · obtain ⟨k,hk⟩ := hk
      refine ⟨p0 ∘ Equiv.swap 0 k,a0 ∘ Equiv.swap 0 k,?_,?_⟩
      · exact harms0.reindex (Equiv.swap 0 k)
      · intro i hit
        have h1 : a0 (Equiv.swap 0 k i) = t := hit
        have h2 : Equiv.swap 0 k i = k := harms0.simple (h1.trans hk.symm)
        exact (Equiv.swap 0 k).injective (h2.trans (Equiv.swap_apply_left 0 k).symm)
    · exact ⟨p0,a0,harms0,fun i hit => absurd ⟨i,hit⟩ hk⟩
  obtain ⟨p,a,harms,hfirst⟩ := hex
  obtain ⟨z,hz,hzv⟩ := (hC v).read harms.distinct harms.image
  obtain ⟨hlow,hall⟩ :=
    harms.forced_agreement ih h4 hn hg hl h6 t hfirst hr hi hw hC hu hb hz hzv
  refine ⟨p,a,z,harms,hfirst,hz,hzv,hlow,?_,?_⟩
  case refine_2 =>
    intro j hj hzj q b T A B
    obtain ⟨hlt,hex,hagree⟩ := hall j hj hzj
    have hm : leastArm b t (w ∘ q) = leastArm a t (w ∘ p) := rerank_least t (w ∘ p) hj
    have hsp : 2 * leastArm b t (w ∘ q) ≤ spare b t (w ∘ q) := spare_min fun i => hw (q i)
    rw [hm] at hsp
    refine ⟨(harms.reindex (rerank j)).smaller_prices ih h4 hn hg hl h6 t,
      sub_pos.mpr hlt,?_,hex,hagree,?_⟩
    · dsimp only [A,B]
      linarith only [hsp,hzj]
    intro i x H ht l hl0
    have hh := (harms.reindex (rerank j)).scalar_gap hl t (rerank_root hfirst hj) hb hw
      (z := z ∘ rerank j) (harms.rerank_cost hzv hj) ht l hl0
    have h0 : (z ∘ rerank j) 0 = z 0 := congrArg z (rerank_fix hj)
    have h1 : (z ∘ rerank j) 1 = z j := congrArg z (Equiv.swap_apply_left 1 j)
    dsimp only at hh
    rw [h0,h1,hm] at hh
    exact hh
  -- Two different split states with a permitted price give the count.
  have key : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      z 0 + 2 * z i ≤ 0 → z 0 + 2 * z j ≤ 0 →
      2 ≤ (univ.filter fun j => j ≠ 0 ∧ z 0 + 2 * z j ≤ 0).card := by
    intro i j hi0 hj0 hij h1 h2
    refine (Finset.card_pair hij).symm.trans_le (Finset.card_le_card ?_)
    intro k hk
    rw [Finset.mem_insert,Finset.mem_singleton] at hk
    rw [Finset.mem_filter]
    rcases hk with rfl | rfl
    · exact ⟨mem_univ _,hi0,h1⟩
    · exact ⟨mem_univ _,hj0,h2⟩
  by_cases c1 : z 0 + 2 * z 1 ≤ 0
  · by_cases c2 : z 0 + 2 * z 2 ≤ 0
    · exact key 1 2 (by decide) (by decide) (by decide) c1 c2
    · have c3 := (hz.2 2 3 (by decide) (by decide) (by decide)).resolve_left c2
      exact key 1 3 (by decide) (by decide) (by decide) c1 c3
  · have c2 := (hz.2 1 2 (by decide) (by decide) (by decide)).resolve_left c1
    have c3 := (hz.2 1 3 (by decide) (by decide) (by decide)).resolve_left c1
    exact key 2 3 (by decide) (by decide) (by decide) c2 c3

end

#print axioms simultaneous_failure

open CycleMidpoint Uniform in
/-- The prices have sparse levels. One level has a circuit deficit for each length threshold.
Every split at a root neighbor has a strict price excess.
One test forces two agreements at all other vertices. The same test
attains the optimal repair rate and balances the vertex prices.
Each path on four vertices gives a price bound. Two consecutive
turns with a cheap remainder constrain the prices at every level.
In the split graph, each interior triangle is isolated and has
equal edge prices. Each longer interior circuit costs at least
three tenths of the gap. The agreement links form a forest after
contraction of edges below a total cost bound.
The sum for minimal cuts exceeds the repair budget. The strict tree bound exceeds the budget.
The trace bound must exceed the budget after every contraction,
even with the charges of two vertices set to zero. Each independent selection
of the specified comparisons must also give an excess.
If the count of cycle pairs is two modulo four, each interior edge requires
an excess after either endpoint price is removed. -/
def ResidualPrices (n : ℕ) : Prop :=
  ∀ {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
    (G : B → Option W × Option W), 4 ≤ Fintype.card (Option W) →
    Fintype.card (Option W) ≤ n → Quartic G → (∀ e, (G e).1 ≠ (G e).2) →
    SixCuts G → AtomicPrices (Fintype.card W) → ∀ w : B → ℝ, (∀ e, 0 ≤ w e) →
    ∀ C : Option W → (B → Bool) → ℝ, (∀ v, StarPrice (star G v) (C v)) →
    C none = (fun _ => 0) → ∀ r : W, SparseLevels (interior G r) w →
    (∃ A B : Finset (Option W), Disjoint A B ∧
      (none ∉ A ∧ Joins G univ A ∧ ∃ X, Circuit G X ∧ vertices G X ⊆ insert none A) ∧
      (none ∉ B ∧ Joins G univ B ∧ ∃ X, Circuit G X ∧ vertices G X ⊆ insert none B) ∧
      (border G A).card + (border G B).card ≤ 24) →
    (∃ t : ℝ, 0 ≤ t ∧
      let P := univ.filter (fun e => t < w e)
      let Q := clusters (interior G r) (univ \ P) univ
      (∀ A ∈ Q.parts, ∃ X, Circuit G X ∧ vertices G X ⊆ (A.image some)ᶜ) ∧
      ∀ k : ℕ, 0 < k → ∃ K : Finset (Finset B), (∀ X ∈ K, Circuit G X ∧ X.card < k) ∧
        (K : Set (Finset B)).PairwiseDisjoint id ∧
        (12 + P.card) * k < 12 + 11 * (∑ A ∈ Q.parts, min k A.card) +
          k * Q.parts.card + 6 * ∑ X ∈ K, (k - X.card)) →
    (∀ v b c, v ≠ none → b ≠ none → c ≠ none → v ≠ b → v ≠ c → b ≠ c →
      ∀ d e f, d ∈ star G v ∩ star G b → e ∈ star G v ∩ star G c →
        f ∈ star G b ∩ star G c → ∀ l, (∀ i ∈ star G v, i ≠ d → i ≠ e →
          i ∉ star G none → l ≤ w i) → ∀ m : ℝ,
      ∃ x, Parity G x ∧ x d = x e ∧ (∃ i ∈ star G v, x i ≠ x d) ∧
        l + min (w d) (w e) + |max (w d) (w e) - w f| + m * (2 - 3 * diff (x d) (x f)) <
          C v x + C b x + C c x) →
    NoSplit G none w C →
    ∀ q, Function.Injective q → univ.image q = star G none →
    ∀ s, ForcedPairs G none q w C s →
    ∀ (ρ : ℝ) (I : Type) [Fintype I] (p : I → ℝ) (x : I → B → Bool) (H : I → Finset B),
    BalancedTest G none q s w (fun y => ∑ v, C v y) ρ p x H → TightStars G {none} C p x →
    (∃ B, LevelCharge G (interior G r) none q s w B (6 * ρ - 1) ∧
      (∀ y, B y ≤ ∑ v, C v y) ∧ ∀ i, 0 < p i → B (x i) = ∑ v, C v (x i)) →
    (∀ t v, t ≠ none → v ≠ none → ∀ e d f i j, Bypass G t v e d f i j →
      ∀ A B : ℝ, (∀ y, Parity G y → y d = y f →
        C t y + C v y ≤ if y e = y d then A else B) →
      6 * ρ - 1 + min (w d) (w f) ≤ 5 * w e + (A + 2 * B) / 3) →
    (∃ (P : PairCharges G none C) (m : Option W → Fin 3),
      (∀ t j, j ≠ m t → P.a t j ≤ 0) ∧
      (∀ t j, P.a t j ≠ 0 → sep p x (P.d t 0) (P.d t j.succ) = 2/3) ∧
      (∀ Y, Parity G Y → (∀ e ∈ star G none, Y e = false) →
        ∀ v, v ≠ none → ∀ d e, color Y true ∩ star G v = {d,e} → d ≠ e →
        (∀ f ∉ star G v, Y f = true → w f = 0) →
        (∀ t, t ≠ v → ∀ j, 0 < P.a t j → Y (P.d t 0) = Y (P.d t j.succ)) →
        w d = 0 ∧ w e = 0 ∧ 3 * (6 * ρ - 1) ≤ C v (fun _ => false) + 2 * C v Y) ∧
      (∀ Y, Parity G Y → (∀ e ∈ star G none, Y e = false) →
        ∀ v t d e f, color Y true ∩ star G v = {d,e} → color Y true ∩ star G t = {e,f} →
        d ≠ e → e ≠ f → d ≠ f → ∀ A : Finset B, color Y true ⊆ insert d (insert e (insert f A)) →
        10 * (∑ a ∈ A, w a) < 3 * (6 * ρ - 1) →
        (∀ a, a ≠ v → ∀ j, 0 < P.a a j → Y (P.d a 0) = Y (P.d a j.succ)) →
        0 < C v (fun _ => false) + 2 * C v Y ∧ 0 < C t (fun _ => false) + 2 * C t Y ∧
        sep p x d e = 2/3 ∧ sep p x e f = 2/3 ∧
        ∀ l : ℝ, 0 ≤ l → (∀ a ∈ A, w a ≤ l) →
          l < max (w d) (max (w e) (w f)) →
          w d = w f ∧ w e ≤ w d ∧ (w e < w d → sep p x d f ≤ 1 - 2 * ρ)) ∧
      ∀ F : Finset B, (∀ e ∈ F, e ∉ star G none) →
      let T := P.split m (univ.filter fun v => P.a v (m v) ≤ 0)
      let low (i : I) := ∃ a : B, 3 * (∑ e ∈ F, w e) + 2 * (∑ e ∈ F.erase a, w e) +
        2 * (∑ e ∈ F \ H i, w e) < 2 * (6 * ρ - 1)
      (Circuit T F → F.card = 3 ∨ 10 * (∑ e ∈ F, w e) < 3 * (6 * ρ - 1) →
        Circuit G F ∧ F.card = 3 ∧ (∀ z ∈ vertices T F, star T z ⊆ F) ∧
        (∀ v ∈ vertices G F, 0 < P.a v (m v)) ∧
        ∀ d ∈ F, ∀ e ∈ F, d ≠ e → w d = w e ∧ sep p x d e = 2/3) ∧
      ∀ D : Finset (Option W), (∀ v ∈ D, 0 < P.a v (m v)) →
        (∀ i, 0 < p i → low i → (∀ v ∈ D, x i (P.d v 0) = x i (P.d v (m v).succ)) →
          ∀ e ∈ D.image (Sum.inr : Option W → B ⊕ Option W),
            ¬ Spans (P.links m) (F.image Sum.inl ∪ (D.image Sum.inr).erase e) {e}) ∧
        ((∀ i, 0 < p i → low i) →
          D.card + 3 * (clusters (P.links m) (F.image Sum.inl ∪ D.image Sum.inr) univ).parts.card ≤
            3 * (clusters (P.links m) (F.image Sum.inl) univ).parts.card)) →
    (∑ d, w d) < bondCost (interior G r) w →
    (intersectionCount G % 4 = 2 → ∀ e ∉ star G none, ∀ v : W,
      e ∈ star G (some v) → ∃ x, Parity G x ∧
        (∑ d, w d) < 6 * w e + ∑ i ∈ univ.erase (some v), C i x) →
    ∀ t, StarPriceSum G C t →
    (∑ d, w d) < (3 - 1/131072) * fee (interior G r) w ∅ + t / 4 →
    (∀ D : Finset W, D.card ≤ 2 → ∀ u,
      StarPriceSum G (fun v => if v ∈ D.image some then fun _ => 0 else C v) u →
      ∀ (S : Finset B) (k b : ℕ), b < k →
      (∀ f : W → W, (∀ e ∈ S, f (interior G r e).1 = f (interior G r e).2) →
        k * ((univ.image f).card - 1) ≤
          b * (univ.filter fun e => f (interior G r e).1 ≠ f (interior G r e).2).card) →
      (∑ d, w d) < 6 * (∑ d ∈ S, w d) + 6 * ((b : ℝ)/k) * fee (interior G r) w S + u / 4) →
    (∃ A L : W → B, (∀ v, A v ∈ star G (some v) ∧ L v ∈ star G (some v) ∧ A v ≠ L v) ∧
      ∀ D, FreePairs G D A L → ∀ M : W → ℝ, (∀ v ∉ D, 0 ≤ M v ∧ ∀ x, C (some v) x ≤ M v) →
      ∀ (S : Finset B) (k b : ℕ), b < k →
      (∀ f : W → W, (∀ e ∈ S, f (interior G r e).1 = f (interior G r e).2) →
        k * ((univ.image f).card - 1) ≤
          b * (univ.filter fun e => f (interior G r e).1 ≠ f (interior G r e).2).card) →
      (∑ d, w d) < 6 * (∑ d ∈ S, w d) +
        6 * (1/9 + 8/9*((b : ℝ)/k)) * fee (interior G r) w S + (∑ v ∈ Dᶜ, M v) / 3) →
    PriceReply G none w C

theorem atomic_prices_of_residual {n : ℕ} (h : ResidualPrices n) : AtomicPrices n := by
  induction n with
  | zero =>
    intro W B _ _ _ _ G h4 hn
    omega
  | succ n ih =>
    have ih' : AtomicPrices n := ih (fun G h4 hn => h G h4 (Nat.le_succ_of_le hn))
    intro W B _ _ _ _ G h4 hn hg hl h6
    apply RootedPrices.to_open hg
    intro w hw C hC hu
    by_contra hf
    obtain ⟨r⟩ : Nonempty W := Fintype.card_pos_iff.mp (by
      rw [Fintype.card_option] at h4
      omega)
    obtain ⟨d,hd,hi⟩ := number_star _ (hg.degree none)
    obtain ⟨s,hblock⟩ := test_of_failure hg hC hd hi hf
    obtain ⟨q,D,ρ,I,hI,p,x,H,hD,h0,hbal,hstars⟩ :=
      ordinary_balance h4 hg hl h6 hd hi hw hC hu hblock
    have hq := hbal.prices.1
    have hs := hbal.sparse (G := interior G r) (fun _ => ⟨away_of_interior,fun h => h.interior r⟩)
    have hf' : ¬ PriceReply G none q D := by
      intro hreply
      obtain ⟨j,y,F,hy,hfee⟩ := test_of_reply hd hi hreply s
      exact (not_le.mpr (hbal.blocked j y F hy)) hfee
    have hfail := mt (circuit_packing_reply h4 hg hl h6 hq hD h0 r) hf'
    push_neg at hfail
    obtain ⟨t₀,ht₀,hnop⟩ := hfail
    dsimp only at hnop
    have hnopack := (not_or.mp hnop).2
    have hnocuts := pair_of_failed_cuts hg hl (mt (matching_reply h4 hg hl h6 hq hD h0 r) hf')
    have pack := circuits_of_failure hg hl r _ (d := 0) (fun _ => 1/6)
      (fun _ _ => by norm_num) (by norm_num) hnopack
    simp only [mul_zero,add_zero] at pack
    have htri := triangle_of_failure ih' h4 hn hg hl h6 hq hD h0 hf'
    have ns := no_split_of_failure ih' h4 hn hg hl h6 hq hD h0 hf'
    have forced := simultaneous_failure ih' h4 hn hg hl h6 hq hD h0 hd hi hbal.blocked
    have he := lt_of_not_ge fun hcost => hf' (bond_reply h4 hg hl h6 hq hD h0 r hcost)
    obtain ⟨t,ht⟩ := star_price_sum_exists hD
    have he' := lt_of_not_ge fun hcost => hf' (strict_tree_reply h4 hg h6 hq hD h0 r ht hcost)
    have hat : AtomicPrices (Fintype.card W) :=
      fun G h4 hlt => ih' G h4 (hlt.trans (by rw [Fintype.card_option] at hn; omega))
    haveI : Nonempty W := ⟨r⟩
    refine hf' (h G h4 hn hg hl h6 hat q hq D hD h0 r hs hnocuts ⟨t₀,ht₀,pack⟩ htri ns
      d hd hi s forced ρ I p x H hbal hstars
      (hbal.level_charge (interior_connected hg r) (fun _ => ⟨away_of_interior,fun h => h.interior r⟩))
      ?_ ?_ he ?_ t ht he' ?_ ?_)
    · intro t v ht hv e b f i j hpath A B hab
      exact hpath.price_gap (u := ⟨none,hv.symm⟩) ht.symm ih' h4 hn hg h6 hbal.floor hd hi hD h0 hab
    · obtain ⟨P,hm,heq⟩ := hstars.ordinary_pairs hd hi (by simp : some r ≠ none) h0
      choose m hm using hm
      refine ⟨P,m,hm,heq,?_,?_,?_⟩
      · intro Y hY ho v hv d e hturn hne hf hsame
        exact hbal.isolated_turn ih' h4 hn hg hl h6 hstars hd hi hD h0 P
          (fun t => ⟨m t,hm t⟩) hY ho hv hturn hne hf hsame
      · intro Y hY ho v t b e f hv ht hbe hef hbf A hA hc ha
        exact hbal.consecutive_turns ih' h4 hn hg hl h6 hstars hd hi hD h0 P
          (fun t => ⟨m t,hm t⟩) hY ho hc (fun _ => ⟨away_of_interior,fun h => h.interior r⟩)
          (hY.interior hg hl ho r) hv ht hbe hef hbf hA ha
      intro F hf T low
      constructor
      · intro hF hwF
        obtain ⟨hc,h3,hpos⟩ := hbal.split_triangle ih' h4 hn hg hl h6 hd hi hD h0 P hm hf hstars heq hF hwF
        have hE : EvenState (interior G r) F := by
          have ho (e) (he : e ∈ star G none) : decide (e ∈ F) = false := by
            simp [show e ∉ F from fun h => hf e h he]
          simpa [color] using (P.split_even hF.even).2.1.interior hg hl ho r
        exact ⟨hc,h3,P.isolated_circuit hg hl hF (fun v hv => by simpa using (hpos v hv).1),
          fun v hv => (hpos v hv).1,hbal.triangle_prices hstars hg hl
            (fun _ => ⟨away_of_interior,fun h => h.interior r⟩) hE hc h3 hf (fun v hv => (hpos v hv).2)⟩
      intro A ha
      constructor
      · rintro i hi' ⟨a,ha'⟩
        exact hbal.mark_forest ih' h4 hn hg hl h6 hd hi hD h0 P hm hf ha hi' ha'
      exact fun hw => hbal.mark_density ih' h4 hn hg hl h6 hd hi hD h0 P hm hf ha hw heq
    · intro hcount e he v hv
      obtain ⟨p,hp,hp'⟩ := number_star _ (hg.degree none)
      obtain ⟨a,ha⟩ := arms_of_simple (h6.simple hg h4) hp hp'
      have hsize : 4 ≤ Fintype.card W := by
        simpa [Rest,Fintype.card_option] using Fintype.card_le_of_injective a ha.simple
      by_contra! hbad
      exact hf' (intersection_reply hsize hg hl hcount he hv (hD _) hbad)
    · intro Y hY u hu S k b hk hd
      exact lt_of_not_ge fun hcost =>
        hf' (two_mark_reply h4 hg h6 hq hD h0 r hY hk hd hu hcost)
    obtain ⟨A,L,hpair,hpaid⟩ := signed_reply h4 hg h6 hq hD h0 r
    refine ⟨A,L,hpair,?_⟩
    intro U hu M hM S k b hk hd
    exact lt_of_not_ge fun hcost => hf' (hpaid U hu M hM S k b hk hd hcost)

#print axioms atomic_prices_of_residual

end RailBridge.Paired
