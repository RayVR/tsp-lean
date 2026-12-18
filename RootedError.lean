import ResidueLayers
import OneLabelMass

/-!
# Split slack at a single label

For each label, start the count on a path from that label.
Each triple with another label on the same initial shore gives
a lower bound for the error at the first label.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

omit [Fintype V] in
private theorem rooted_arm_error {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (a b c : V) (p r : ℕ) (hr : q a = k*p+r) :
    (r : ℝ) ≤ triError k q (lengthSum L) a b c ∨
      (k : ℝ) ≤ r + (lengthSum L a b : ℝ) + triError k q (lengthSum L) a b c := by
  let D := lengthSum L
  let C := armPrice k q D
  let u := armError k q D
  have hid (i j) : u i j + D i j + q i + q j = 2 * (k*C i j) :=
    (arm_total hk q D i j (he i j)).trans (Nat.mul_assoc _ _ _)
  have ha := hid a b
  have hb := hid a c
  have hc := hid b c
  unfold triError
  by_cases hle : C a b + C a c ≤ C b c + p
  · left
    have hmul := Nat.mul_le_mul_left k hle
    rw [Nat.mul_add,Nat.mul_add] at hmul
    have ht : D b c ≤ D a b + D a c := by
      unfold D
      rw [length_symm L a b]
      exact lengthSum_triangle _ _ _ _
    have hh : 2*r ≤ u a b + u a c + u b c := by omega
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at hcast
    dsimp only [D,u] at hcast
    linarith only [hcast]
  · right
    have hmul := Nat.mul_le_mul_left k (Nat.succ_le_of_lt (lt_of_not_ge hle))
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add] at hmul
    have ht := lengthSum_triangle L a b c
    change D a c ≤ D a b + D b c at ht
    have hh : 2*k ≤ 2*r + 2*D a b + u a b + u a c + u b c := by omega
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at hcast
    dsimp only [D,u] at hcast
    linarith only [hcast]

omit [Fintype V] in
private theorem label_layer_error {k : ℕ} (hk : 0 < k)
    (L : Multiset (Finset V)) (q : V → ℕ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (i : V) (p r t h G : ℕ) (hr : q i = k*p+r)
    (hmin : 2*t ≤ r+1) (hhigh : r+G+2*t ≤ k+1) (ht : h < t)
    (A : Finset V) (hnear : ∀ j ∈ A, lengthSum L i j ≤ 2*h + G)
    (a b c : V) (hi : i=a ∨ i=b ∨ i=c) (hhit : 2 ≤ hits A a b c) :
    (t:ℝ) ≤ h + triError k q (lengthSum L) a b c := by
  have hpair (j l) (hj : j ∈ A) :
      (t:ℝ) ≤ h + triError k q (lengthSum L) i j l := by
    rcases rooted_arm_error hk L q he i j l p r hr with he' | he'
    · have hh : (t:ℝ) ≤ h + (r:ℝ) := by exact_mod_cast (show t ≤ h+r by omega)
      linarith only [he',hh]
    · have hh : (t:ℝ) + r + lengthSum L i j ≤ h + (k:ℝ) := by
        exact_mod_cast (show t + r + lengthSum L i j ≤ h+k by have := hnear j hj; omega)
      linarith only [he',hh]
  have htwo (j l) (hj : j ∈ A ∨ l ∈ A) :
      (t:ℝ) ≤ h + triError k q (lengthSum L) i j l := by
    rcases hj with hj | hl
    · exact hpair j l hj
    rw [triError_right (length_symm L) q k i l j]
    exact hpair l j hl
  have hmem (j l m) (hs : 2 ≤ hits A j l m) : l ∈ A ∨ m ∈ A := by
    unfold hits at hs
    split_ifs at hs <;> first | omega | tauto
  rcases hi with hi | hi | hi
  · subst a
    exact htwo b c (hmem i b c hhit)
  · subst b
    rw [triError_left (length_symm L) q k i a c]
    exact htwo a c (hmem i a c (by unfold hits at *; omega))
  subst c
  rw [triError_right (length_symm L) q k a i b,triError_left (length_symm L) q k i a b]
  exact htwo a b (hmem i a b (by unfold hits at *; omega))

private theorem rooted_layers (hu : TripleWeights U)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (H : ℕ) (hcap : ∀ a b, lengthSum L a b ≤ H) (i v : V)
    (p r t : ℕ) (hr : q i = k*p+r)
    (hmin : 2*t ≤ r+1) (hhigh : r+(H-lengthSum L i v)+2*t ≤ k+1)
    (ht : t ≤ lengthSum L i v) :
    2 * (t:ℝ) ≤ weigh U (triError k q (lengthSum L)) + totalSpare U L := by
  obtain ⟨S,A,hsub,hs,_,hnear,_⟩ := root_tail L hl i v H hcap
  let e := triError k q (lengthSum L)
  let B (h : ℕ) := fun a b c => if (t:ℝ) ≤ h + e a b c then (1:ℝ) else 0
  have hstep (h : ℕ) (hh : h ∈ range t) : 2 ≤ weigh U (B h) + spare U (S h) := by
    have hh' := (mem_range.mp hh).trans_le ht
    have hl' := hm (S h) (hs h hh').1
    have hdata : large (A h) ∧ spare U (A h) = spare U (S h) := by
      rw [(hs h hh').2.2.1]
      split
      · exact ⟨hl',rfl⟩
      · exact ⟨⟨hl'.2,by simpa using hl'.1⟩,spare_compl _ _⟩
    have hm' := one_label_mass hu hdata.1 (hs h hh').2.2.2.1
    rw [hdata.2] at hm'
    apply hm'.trans
    apply add_le_add_right
    apply weigh_le hu
    intro a b c
    split
    · rename_i hhits
      exact le_of_eq (if_pos (label_layer_error hk L q he i p r t h _ hr hmin hhigh
        (mem_range.mp hh) (A h) (hnear h hh') a b c hhits.1 hhits.2)).symm
    · dsimp only [B]
      split <;> norm_num
  have htot := sum_le_sum hstep
  rw [sum_add_distrib,← map_sum,sum_const,card_range,nsmul_eq_mul,mul_comm _ (2:ℝ)] at htot
  apply htot.trans
  apply add_le_add
  · apply weigh_le hu
    intro a b c
    simp only [sum_apply,B]
    exact layer_count t (e a b c) (triError_nonneg _ _ _ _ _ _)
  · refine le_trans ?_ (diameter_spare hu L hm _ S hsub)
    exact sum_le_sum_of_subset_of_nonneg (range_mono ht)
      (fun h hh _ => spare_nonneg hu (hm _ (hs h (mem_range.mp hh)).1))

/-- A large positive adjusted length at one label limits its distance to every other label. -/
theorem rooted_error_bound (hu : TripleWeights U)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (u : ℕ) (hcap : ∀ a b, lengthSum L a b ≤ k+u) (i v : V) (p : ℕ) :
    let s := (q i:ℝ) - k * (p:ℝ)
    let Z := weigh U (triError k q (lengthSum L)) + totalSpare U L
    s ≤ Z ∨ (lengthSum L i v:ℝ) ≤ u + s + Z := by
  intro s Z
  have hn : 0 ≤ Z := add_nonneg (error_nonneg hu _ _ _) (totalSpare_nonneg hu L hm)
  by_contra! h
  have hr : k*p ≤ q i := by
    have ht : (k:ℝ)*p ≤ q i := by dsimp only [s] at h; linarith
    exact_mod_cast ht
  let r := q i - k*p
  have hsr : s = r := by unfold r s; rw [Nat.cast_sub hr, Nat.cast_mul]
  let b := min r (lengthSum L i v - u - r)
  have hb : Z < (b:ℝ) := by
    have hn' : u + r ≤ lengthSum L i v := by
      have hh : (u:ℝ) + r ≤ lengthSum L i v := by linarith
      exact_mod_cast hh
    unfold b
    rw [Nat.cast_min,← Nat.sub_add_eq,Nat.cast_sub hn',Nat.cast_add]
    exact lt_min (by linarith) (by linarith)
  let t := (b+1)/2
  have ht : b ≤ 2*t ∧ 2*t ≤ b+1 := by unfold t; omega
  have hpos : 0 < b := by exact_mod_cast hn.trans_lt hb
  have hc := hcap i v
  have hb1 : b ≤ r := min_le_left _ _
  have hb2 : b ≤ lengthSum L i v - u - r := min_le_right _ _
  have ht' := rooted_layers hu hk L q hm hl he (k+u) hcap i v p r t
    (by unfold r; omega) (by omega) (by omega) (by omega)
  have hh : (b:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast ht.1
  exact (not_lt_of_ge (hh.trans ht')) hb

#print axioms rooted_error_bound


end
end HalfCuts
