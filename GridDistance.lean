import GridCycle
import EqualPaths

/-!
# Integer coordinates for separated copies of a metric

The coordinates give the distances within each copy and separate
the copies. The ratio of box volume to the number of points is
independent of the number of translations.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

variable {A V : Type} [Fintype A]

/-- Maximum coordinate difference on an integer box. -/
def boxDist (u : V → A → ℕ) (i j : V) : ℕ :=
  univ.sup fun a => Nat.dist (u i a) (u j a)

theorem box_coord (u : V → A → ℕ) (i j : V) (a : A) :
    Nat.dist (u i a) (u j a) ≤ boxDist u i j :=
  le_sup (f := fun a => Nat.dist (u i a) (u j a)) (mem_univ a)

theorem box_symm (u : V → A → ℕ) (i j : V) : boxDist u i j = boxDist u j i := by
  unfold boxDist
  simp_rw [Nat.dist_comm (u i _) (u j _)]

theorem box_triangle (u : V → A → ℕ) (i j l : V) :
    boxDist u i l ≤ boxDist u i j + boxDist u j l := by
  refine Finset.sup_le fun a _ => ?_
  exact (Nat.dist.triangle_inequality _ (u j a) _).trans
    (add_le_add (box_coord u i j a) (box_coord u j l a))

theorem box_bound {u : V → A → ℕ} {L : ℕ}
    (h : ∀ i a, u i a < L) (i j : V) : boxDist u i j ≤ L := by
  apply Finset.sup_le
  intro a _
  have := h i a
  have := h j a
  unfold Nat.dist
  omega

variable {n k B : ℕ} {f : V → V → ℕ} {a : Fin k → V}

/-- The translation and the distance to a base city use the same axis. -/
def site (B : ℕ) (a : Fin k → V) (f : V → V → ℕ) (p : (Fin k → Fin n) × V)
    (j : Fin k) : ℕ :=
  (3*B) * (p.1 j).val + f p.2 (a j)

theorem site_range (hB : 0 < B) (hb : ∀ i j, f i j ≤ B)
    (p : (Fin k → Fin n) × V) (j) : site B a f p j < 3*B*n := by
  have h : 3*B*((p.1 j).val + 1) ≤ 3*B*n := Nat.mul_le_mul_left _ (p.1 j).isLt
  rw [mul_add,mul_one] at h
  unfold site
  have := hb p.2 (a j)
  omega

theorem site_same (B : ℕ) (ha : Function.Surjective a)
    (hd : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j l, f i l ≤ f i j + f j l) (i : Fin k → Fin n) (v w : V) :
    boxDist (site B a f) (i,v) (i,w) = f v w := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    simp only [site,Nat.dist_add_add_left]
    have := ht v w (a j)
    have hh := ht w v (a j)
    rw [hs w v] at hh
    unfold Nat.dist
    omega
  obtain ⟨j,hj⟩ := ha w
  simpa only [site,hj,hd,Nat.dist_add_add_left,Nat.dist_zero_right] using
    box_coord (site B a f) (i,v) (i,w) j

theorem site_different (a : Fin k → V) (hb : ∀ i j, f i j ≤ B)
    {i j : Fin k → Fin n} (hne : i ≠ j) (v w : V) :
    2*B ≤ boxDist (site B a f) (i,v) (j,w) := by
  obtain ⟨b,hne'⟩ := Function.ne_iff.mp hne
  apply le_trans _ (box_coord _ _ _ b)
  have h : 3*B ≤ Nat.dist (3*B*(i b).val) (3*B*(j b).val) := by
    rw [Nat.dist_mul_left]
    exact Nat.le_mul_of_pos_right _ (Nat.dist_pos_of_ne (fun h => hne' (Fin.ext h)))
  have := hb v (a b)
  have := hb w (a b)
  simp only [site,Nat.dist] at h ⊢
  omega

theorem site_injective (hB : 0 < B) (ha : Function.Surjective a)
    (hd : ∀ i, f i i = 0) (hp : ∀ i j, i ≠ j → 0 < f i j)
    (hb : ∀ i j, f i j ≤ B) : Function.Injective (site (n := n) B a f) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ h
  have hi : i = j := by
    by_contra hn
    have he : boxDist (site B a f) (i,v) (j,w) ≤ 0 :=
      Finset.sup_le fun b _ => by rw [h,Nat.dist_self]
    have := site_different a hb hn v w
    omega
  subst j
  have hv : v = w := by
    by_contra hn
    obtain ⟨b,hb'⟩ := ha w
    have he := congrFun h b
    simp only [site,hb',hd] at he
    have := hp v w hn
    omega
  rw [hv]

theorem site_step (a : Fin k → V) (hb : ∀ i j, f i j ≤ B) {i j : Fin k → Fin n}
    (h : ∀ b, Nat.dist (i b).val (j b).val ≤ 2) (v w : V) :
    boxDist (site B a f) (i,v) (j,w) ≤ 7*B := by
  apply Finset.sup_le
  intro b _
  have ht : Nat.dist (3*B*(i b).val) (3*B*(j b).val) ≤ 6*B := by
    rw [Nat.dist_mul_left]
    exact (Nat.mul_le_mul_left _ (h b)).trans (by omega)
  have := hb v (a b)
  have := hb w (a b)
  simp only [site,Nat.dist] at ht ⊢
  omega

#print axioms site_same
#print axioms site_step

end
end RailBridge.Layers
