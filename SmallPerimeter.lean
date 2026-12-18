import TriplePriceCap
import TriangleLeg

/-!
# Residual prices on triples of small perimeter

At a vertex of a triple, add the two incident prices and subtract the opposite price.
If each result is zero or one, then all three have the same parity.
A perimeter below three forces three zeros.
The triangle error then bounds the adjusted leaf length.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

private theorem small_leg (k H W R : ℝ) (hk : 0 < k)
    (hlo : W + R ≤ k) (hhi : H + W + R ≤ 2*k)
    (i j l : ℕ) (x y z : ℝ) (hz : 0 ≤ z) (ht : z ≤ x+y) (hx : x ≤ H) (hy : y ≤ H)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : (a+b+c)/2 < R)
    (s : ℝ) (hs : -W ≤ s) (hs' : s ≤ W)
    (hid : a + b - c + (x + y - z) + 2*s =
      2*k * ((i : ℝ) + (j : ℝ) - (l : ℝ))) :
    l ≤ i + j ∧ i + j ≤ l + 1 ∧ (i + j = l → s ≤ (a+b+c)/2) := by
  refine ⟨?_,?_,?_⟩
  · by_contra hl
    have hh : (i : ℝ) + (j : ℝ) + 1 ≤ (l : ℝ) := by
      exact_mod_cast (show i+j+1 ≤ l by omega)
    linarith only [hid,hs,hlo,he,ha,hb,ht,mul_le_mul_of_nonneg_left hh hk.le]
  · by_contra hl
    have hh : (l : ℝ) + 2 ≤ (i : ℝ) + (j : ℝ) := by
      exact_mod_cast (show l+2 ≤ i+j by omega)
    linarith only [hid,hs',hhi,he,hc,hx,hy,hz,mul_le_mul_of_nonneg_left hh hk.le]
  · intro h
    rw [← h,Nat.cast_add] at hid
    linarith only [hid,ht,ha,hb]

omit [Fintype V] [DecidableEq V] in
private theorem small_perimeter {k : ℕ} (hk : 0 < k)
    (D : V → V → ℕ) (ht : ∀ i j l, D i l ≤ D i j + D j l)
    (hs : ∀ i j, D i j = D j i) (q : V → ℕ) (s : V → ℝ) (f : V → V → ℕ)
    (hc : ∀ i j, (armError k q D i j : ℝ) + D i j + s i + s j =
      2 * k * (f i j : ℝ))
    (H W R : ℝ) (hH : ∀ i j, (D i j : ℝ) ≤ H) (hW : ∀ i, -W ≤ s i ∧ s i ≤ W)
    (hlo : W + R ≤ k) (hhi : H + W + R ≤ 2*k)
    (a b c : V) (hp : f a b + f a c + f b c < 3)
    (he : triError k q D a b c < R) :
    s a ≤ triError k q D a b c ∧ s b ≤ triError k q D a b c ∧
      s c ≤ triError k q D a b c := by
  unfold triError at he ⊢
  let e := fun i j => (armError k q D i j : ℝ)
  let d := fun i j => (D i j : ℝ)
  have hn (i j) : 0 ≤ e i j := Nat.cast_nonneg _
  have hd (i j) : 0 ≤ d i j := Nat.cast_nonneg _
  have hatt : d b c ≤ d a b + d a c := by
    dsimp only [d]; exact_mod_cast (show D b c ≤ D a b + D a c by rw [hs a b]; exact ht b a c)
  have hbtt : d a c ≤ d a b + d b c := by dsimp only [d]; exact_mod_cast ht a b c
  have hctt : d a b ≤ d a c + d b c := by
    dsimp only [d]; exact_mod_cast (show D a b ≤ D a c + D b c by rw [hs b c]; exact ht a c b)
  have h1 := hc a b
  have h2 := hc a c
  have h3 := hc b c
  have leg := small_leg (k:ℝ) H W R (Nat.cast_pos.mpr hk) hlo hhi
  have ha := leg (f a b) (f a c) (f b c) (d a b) (d a c) (d b c) (hd b c)
    hatt (hH a b) (hH a c) _ _ _ (hn a b) (hn a c) (hn b c) he (s a)
    (hW a).1 (hW a).2 (by dsimp only [e,d]; linarith only [h1,h2,h3])
  have hb := leg (f a b) (f b c) (f a c) (d a b) (d b c) (d a c) (hd a c)
    hbtt (hH a b) (hH b c) _ _ _ (hn a b) (hn b c) (hn a c)
    (by dsimp only [e]; linarith only [he]) (s b) (hW b).1 (hW b).2
    (by dsimp only [e,d]; linarith only [h1,h2,h3])
  have hc' := leg (f a c) (f b c) (f a b) (d a c) (d b c) (d a b) (hd a b)
    hctt (hH a c) (hH b c) _ _ _ (hn a c) (hn b c) (hn a b)
    (by dsimp only [e]; linarith only [he]) (s c) (hW c).1 (hW c).2
    (by dsimp only [e,d]; linarith only [h1,h2,h3])
  have hsb := hb.2.2 (by omega)
  have hsc := hc'.2.2 (by omega)
  dsimp only [e] at hsb hsc
  exact ⟨ha.2.2 (by omega),by linarith only [hsb],by linarith only [hsc]⟩

/-- When a residual of cost below two has short arms, the total triple error
bounds each adjusted leaf length from above. -/
theorem adjusted_leaf_cap (hu : TripleWeights U) {k : ℕ} (hk : 0 < k)
    (L : Multiset (Finset V)) (q : V → ℕ) (s : V → ℝ) (f : V → V → ℕ)
    (hf : objective (fun i j => (f i j : ℝ)) (used U) < 2)
    (hc : ∀ i j, (armError k q (lengthSum L) i j : ℝ) + lengthSum L i j + s i + s j =
      2 * k * (f i j : ℝ))
    (H W : ℝ) (hH : ∀ i j, (lengthSum L i j : ℝ) ≤ H)
    (hW : ∀ i, -W ≤ s i ∧ s i ≤ W)
    (hlo : W + weigh U (triError k q (lengthSum L)) < k)
    (hhi : H + W + weigh U (triError k q (lengthSum L)) < 2*k)
    (i : V) : s i ≤ weigh U (triError k q (lengthSum L)) := by
  by_contra! hi
  let R := min (s i) (min ((k : ℝ) - W) (2*k - H - W))
  have hh : weigh U (triError k q (lengthSum L)) < R :=
    lt_min hi (lt_min (by linarith) (by linarith))
  have hr := lt_of_le_of_lt (error_nonneg hu k q (lengthSum L)) hh
  have h1 : R ≤ s i := min_le_left _ _
  have h2 : R ≤ min ((k : ℝ) - W) (2*k - H - W) := min_le_right _ _
  obtain ⟨h2a,h2b⟩ := le_min_iff.mp h2
  apply (not_lt_of_gt hh)
  refine triple_price_cap hu f hf _ (triError_nonneg _ _ _) i R hr ?_
  intro a b c _ _ _ hmem hp
  by_contra! he
  obtain ⟨ha,hb,hc'⟩ := small_perimeter hk (lengthSum L) (lengthSum_triangle L)
    (length_symm L) q s f hc H W R hH hW (by linarith) (by linarith) a b c hp he
  rcases hmem with rfl | rfl | rfl <;> linarith

#print axioms adjusted_leaf_cap


end
end HalfCuts
