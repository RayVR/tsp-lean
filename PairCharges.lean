import PriceWitness
import ForkSwitch

/-!
# Signed charges on the three pairs at each vertex

For a price with split sum zero, the coefficient of a pair
is the sum of the state zero price and twice the split price, divided by six.
An ordinary vertex has at most one positive coefficient.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {r q : Fin 4 → E}
    {C : V → (E → Bool) → ℝ} {p : I → ℝ} {x : I → E → Bool} {Z : Fin 4 → ℝ}

/-- The port orders and coefficients of the local state prices. -/
structure PairCharges (g : E → V × V) (u : V) (C : V → (E → Bool) → ℝ) where
  d : V → Fin 4 → E
  a : V → Fin 3 → ℝ
  inj : ∀ v, Function.Injective (d v)
  star_eq : ∀ v, univ.image (d v) = star g v
  root : ∀ j, a u j = 0
  read : ∀ v y, Parity g y →
    C v y = ∑ j : Fin 3, a v j * (2 - 3 * diff (y (d v 0)) (y (d v j.succ)))

omit [Fintype V] in
private theorem read_pairs (hq : Function.Injective q) (hi : univ.image q = star g t)
    (hs : Z 1 + Z 2 + Z 3 = 0) {y : E → Bool} (hy : Parity g y) :
    Z (cutState (y ∘ q)) = ∑ j : Fin 3, (Z 0 + 2 * Z j.succ) / 6 *
      (2 - 3 * diff (y (q 0)) (y (q j.succ))) := by
  have he := star_mean (p := fun _ : Unit => 1) (x := fun _ => y)
    ⟨by simp,by simp⟩ (fun _ => hy) hq hi hs
  simp only [sep,rate,Fintype.sum_unique,one_mul] at he
  rw [Fin.sum_univ_three]
  change _ = (Z 0 + 2 * Z 1) / 6 * (2 - 3 * diff (y (q 0)) (y (q 1))) +
    (Z 0 + 2 * Z 2) / 6 * (2 - 3 * diff (y (q 0)) (y (q 2))) +
    (Z 0 + 2 * Z 3) / 6 * (2 - 3 * diff (y (q 0)) (y (q 3)))
  linarith only [he]

omit [Fintype V] in
/-- Keep a specified order at the second vertex. At all other
nonroot vertices retain a mark from the optimal prices. -/
theorem TightStars.pair_charges (h : TightStars g {u,t} C p x)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (ht : t ≠ u)
    (hu : C u = fun _ => 0) (hq : Function.Injective q) (hq' : univ.image q = star g t)
    (hs : Z 1 + Z 2 + Z 3 = 0) (hread : ∀ y, C t y = Z (cutState (y ∘ q))) :
    ∃ P : PairCharges g u C, P.d t = q ∧ (∀ j, P.a t j = (Z 0 + 2 * Z j.succ) / 6) ∧
      (∀ v, v ≠ t → ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0) ∧
      ∀ v, v ≠ t → ∀ j : Fin 3, P.a v j ≠ 0 → sep p x (P.d v 0) (P.d v j.succ) = 2/3 := by
  have hv (v : V) : ∃ (d : Fin 4 → E) (A : Fin 4 → ℝ),
      Function.Injective d ∧ univ.image d = star g v ∧
      A 1 + A 2 + A 3 = 0 ∧ (∀ y, C v y = A (cutState (y ∘ d))) ∧
      (v = u → A = fun _ => 0) ∧ (v = t → d = q ∧ A = Z) ∧
      (v ≠ t → ∃ m : Fin 3, ∀ j : Fin 3, j ≠ m → A 0 + 2 * A j.succ ≤ 0) ∧
      (v ≠ t → ∀ j : Fin 3, A 0 + 2 * A j.succ ≠ 0 → sep p x (d 0) (d j.succ) = 2/3) := by
    by_cases he : v = u
    · subst v
      exact ⟨r,fun _ => 0,hr,hi,by simp,by simp [hu],fun _ => rfl,fun h => (ht h.symm).elim,
        fun _ => ⟨0,by simp⟩,by simp⟩
    by_cases he' : v = t
    · subst v
      exact ⟨q,Z,hq,hq',hs,hread,fun h => (ht h).elim,fun _ => ⟨rfl,rfl⟩,
        fun h => (h rfl).elim,fun h => (h rfl).elim⟩
    obtain ⟨_,d,m,A,hd,hd',hm,_,hs,ha,hn,_,heq⟩ := h v (by simp [he,he'])
    refine ⟨d,A,hd,hd',hs,ha,fun h => (he h).elim,fun h => (he' h).elim,fun _ => ?_,
      fun _ j => (heq j.succ (Fin.succ_ne_zero j)).2⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hm
    exact ⟨j,fun i hh => hn i.succ (Fin.succ_ne_zero _) (Fin.succ_injective _ |>.ne hh)⟩
  choose d A hd hd' hs ha hu' ht' hn heq using hv
  let P : PairCharges g u C := {
    d := d
    a := fun v j => (A v 0 + 2 * A v j.succ) / 6
    inj := hd
    star_eq := hd'
    root := fun j => by simp [hu' u rfl]
    read := fun v y hy => (ha v y).trans (read_pairs (hd v) (hd' v) (hs v) hy) }
  refine ⟨P,(ht' t rfl).1,fun j => by simp [P,(ht' t rfl).2],fun v hvt => ?_,?_⟩
  · obtain ⟨m,hm⟩ := hn v hvt
    exact ⟨m,fun j hj => div_nonpos_of_nonpos_of_nonneg (hm j hj) (by norm_num)⟩
  exact fun v hv j hj => heq v hv j fun h => hj (by simp [P,h])

omit [Fintype V] in
/-- At an ordinary optimum all nonzero coefficients have exact separation. -/
theorem TightStars.ordinary_pairs (hs : TightStars g {u} C p x)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (ht : t ≠ u)
    (hu : C u = fun _ => 0) :
    ∃ P : PairCharges g u C, (∀ v, ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0) ∧
      ∀ v (j : Fin 3), P.a v j ≠ 0 → sep p x (P.d v 0) (P.d v j.succ) = 2/3 := by
  obtain ⟨_,d,j,A,hd,hd',hj,_,hsum,hread,hn,_,hsep⟩ := hs t (by simpa)
  have hs' : TightStars g {u,t} C p x := fun v hv =>
    hs v (fun h => hv (mem_insert.mpr (.inl (mem_singleton.mp h))))
  obtain ⟨P,hq,ha,hm,heq⟩ := hs'.pair_charges hr hi ht hu hd hd' hsum hread
  have hpos (v) : ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0 := by
    by_cases hv : v = t
    · subst v
      obtain ⟨m,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      refine ⟨m,fun i h => ?_⟩
      rw [ha]
      exact div_nonpos_of_nonpos_of_nonneg
        (hn _ (Fin.succ_ne_zero i) ((Fin.succ_injective _).ne h)) (by norm_num)
    exact hm v hv
  refine ⟨P,hpos,fun v i h => ?_⟩
  by_cases hv : v = t
  · subst v
    rw [hq]
    exact (hsep i.succ (Fin.succ_ne_zero i)).2 (fun hz => h (by rw [ha,hz,zero_div]))
  exact heq v hv i h

namespace PairCharges

variable (P : PairCharges g u C)

/-- Charges on pairs whose agreement bit stays the same. -/
def retained {A : Type} [DecidableEq A] (Y : E → A) (y : E → Bool) : ℝ :=
  ∑ v, ∑ j : Fin 3, if Y (P.d v 0) = Y (P.d v j.succ) then
    P.a v j * (2 - 3 * diff (y (P.d v 0)) (y (P.d v j.succ))) else 0

/-- The signed sum on pairs whose agreement bit changes.
Only pairs with equal final colors contribute. -/
def changed {A : Type} [DecidableEq A] (Y : E → A) (z : E → Bool) : ℝ :=
  ∑ v, ∑ j : Fin 3, if Y (P.d v 0) = Y (P.d v j.succ) then 0 else
    if z (P.d v 0) = z (P.d v j.succ) then P.a v j else 0

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A changed bit contributes exactly its coefficient on agreement
in the third copy. An unchanged bit keeps its initial charge. -/
theorem three_bits {Y y z : E → Bool} (hz : z = y ∨ z = fun d => y d ^^ Y d)
    (e f : E) (l : ℝ) :
    l * (2 - 3 * diff (y e) (y f)) +
      l * (2 - 3 * diff (y e ^^ Y e) (y f ^^ Y f)) + l * (2 - 3 * diff (z e) (z f)) =
      3 * ((if Y e = Y f then l * (2 - 3 * diff (y e) (y f)) else 0) +
        if Y e = Y f then 0 else if z e = z f then l else 0) := by
  have hb (a b c d : Bool) (l : ℝ) :
      l * (2 - 3 * diff a b) + l * (2 - 3 * diff (a ^^ c) (b ^^ d)) +
        l * (2 - 3 * diff a b) =
      3 * ((if c = d then l * (2 - 3 * diff a b) else 0) +
        if c = d then 0 else if a = b then l else 0) := by
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [diff] <;> ring
  rcases hz with rfl|rfl
  · exact hb _ _ _ _ _
  rw [add_comm (l * _) (l * _)]
  have hh := hb (y e ^^ Y e) (y f ^^ Y f)
    (Y e) (Y f) (l)
  by_cases hb' : Y e = Y f
  · simpa [hb',diff] using hh
  simpa [hb'] using hh

/-- Count one row and its reversal. The signed sum of changed coefficients
is one third of the price decrease from the constant coloring to the change. -/
theorem two_prices {Y y : E → Bool} (hY : Parity g Y) (hy : Parity g y) :
    3 * ((∑ v, C v y) + ∑ v, C v (fun d => y d ^^ Y d)) =
      6 * P.retained Y y + ∑ v, (C v (fun _ => false) - C v Y) := by
  have hz : Parity g (fun _ => false) := fun _ => by simp
  simp only [retained,P.read _ _ hy,P.read _ _ (hy.xor hY),P.read _ _ hz,P.read _ _ hY,
    ← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
  generalize y (P.d v 0) = a
  generalize y (P.d v j.succ) = b
  generalize Y (P.d v 0) = c
  generalize Y (P.d v j.succ) = d
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [diff] <;> ring

/-- Count a row, its reversal on an even set and one of these two rows again. -/
theorem three_prices {Y y z : E → Bool} (hY : Parity g Y) (hy : Parity g y)
    (hz : z = y ∨ z = fun d => y d ^^ Y d) :
    (∑ v, C v y) + (∑ v, C v (fun d => y d ^^ Y d)) + (∑ v, C v z) =
      3 * (P.retained Y y + P.changed Y z) := by
  have he : Parity g z := by rcases hz with rfl|rfl; exact hy; exact hy.xor hY
  simp only [retained,changed,P.read _ _ hy,P.read _ _ (hy.xor hY),P.read _ _ he,
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
  exact three_bits hz _ _ _

/-- The ordinary marks can remove every retained charge in mean
if each vertex has at most one retained positive coefficient. -/
theorem affordable (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (s : Fin 4)
    {A : Type} [DecidableEq A] {Y : E → A} (hm : ∀ v, ∃ m : Fin 3, ∀ j, j ≠ m →
      Y (P.d v 0) = Y (P.d v j.succ) → P.a v j ≤ 0) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool) (H : I → Finset E),
      AffordableTest g u r s p x H ∧ (∑ i, p i * P.retained Y (x i)) ≤ 0 := by
  choose m hm using hm
  obtain ⟨I,hI,p,x,H,b,hsep⟩ := (rooted_prices_iff_affordable hg hr hi).mp hp
    s P.d P.inj P.star_eq (fun v => (m v).succ) (fun _ => Fin.succ_ne_zero _)
  refine ⟨I,hI,p,x,H,b,?_⟩
  unfold retained
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_nonpos fun v _ => ?_
  rw [sum_comm]
  refine sum_nonpos fun j _ => ?_
  by_cases hv : v = u
  · simp [hv,P.root]
  by_cases he : Y (P.d v 0) = Y (P.d v j.succ)
  · simp only [if_pos he,mul_left_comm (p _) (P.a v j),← mul_sum,comparison_mean b.mass]
    by_cases hj : j = m v
    · rw [hj,(hsep v hv).1]
      norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (hm v j hj he)
      (by linarith only [(hsep v hv).2 j.succ (Fin.succ_ne_zero _)])
  simp [he]

end PairCharges

#print axioms TightStars.pair_charges
#print axioms TightStars.ordinary_pairs
#print axioms PairCharges.two_prices
#print axioms PairCharges.three_prices
#print axioms PairCharges.affordable

end
end RailBridge.Paired
