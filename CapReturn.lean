import CapWordCuts

/-!
# Merge a return on a short word

For three consecutive positions a, x, a the identification of a and x
costs at most one class. A cost is possible only if the selection misses
the two incident sides. No condition on the other words is necessary.
-/

namespace RailBridge.CapWord

open Finset
noncomputable section

variable {V A I J : Type} {U : Word I V} {W : Word J V}

def fold (U : Word I V) (q : V → A) : Word I A :=
  ⟨q ∘ U.pos,U.next,U.cyclic⟩

variable [DecidableEq V]

/-- Two exits from the same label force a return in at most five positions. -/
theorem return_at [Fintype I] (hs : Fintype.card I ≤ 5) {a : V}
    (he : 2 ≤ exits U {a}) :
    ∃ i, U.pos i ≠ a ∧ U.pos (U.next.symm i) = a ∧ U.pos (U.next i) = a := by
  by_contra! hn
  let f (i : I) := if U.pos i ∈ ({a} : Finset V) ∧ U.pos (U.next i) ∉ ({a} : Finset V)
    then 1 else 0
  have h (i : I) : f (U.next.symm i) + f i + f (U.next i) ≤ 1 := by
    specialize hn i
    simp only [f,mem_singleton,Equiv.apply_symm_apply]
    split_ifs <;> first | decide | tauto
  have hl := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp U.next.symm f,
    Equiv.sum_comp U.next f] at hl
  change 2 ≤ ∑ i, f i at he
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hl
  omega

variable [Fintype V]

section
variable [Fintype I] [Fintype J]

theorem Cuts.fold [DecidableEq A] (h : Cuts U W) {q : V → A} (hq : Function.Surjective q) :
    Cuts (CapWord.fold U q) (CapWord.fold W q) := by
  rintro S ⟨v,hv⟩ ⟨w,hw⟩
  obtain ⟨a,rfl⟩ := hq v
  obtain ⟨b,rfl⟩ := hq w
  have hh := h (univ.filter (fun u => q u ∈ S)) ⟨a,by simp [hv]⟩ ⟨b,by simp [hw]⟩
  simpa [exits,CapWord.fold] using hh

end

/-- Drop a and send it to x. -/
def merge {x a : V} (hx : x ≠ a) (v : V) : {w : V // w ≠ a} :=
  if hv : v = a then ⟨x,hx⟩ else ⟨v,hv⟩

omit [Fintype V] in
theorem merge_surjective {x a : V} (hx : x ≠ a) : Function.Surjective (merge hx) := by
  rintro ⟨v,hv⟩
  exact ⟨v,by simp [merge,hv]⟩

/-- A partition that respects a selected side still respects its image.
The deficit drops by at most one, and only if the two labels were distinct. -/
theorem merge_deficit {x a : V} (hx : x ≠ a) (g : V → V) :
    ∃ p : {w : V // w ≠ a} → {w : V // w ≠ a},
      (∀ u v, g u = g v → p (merge hx u) = p (merge hx v)) ∧
      deficit g ≤ deficit p + (if g a = g x then 0 else 1) := by
  let A := {w : V // w ≠ a}
  letI : Nonempty A := ⟨⟨x,hx⟩⟩
  let r (v : V) := if v = g a then g x else v
  let f : A → V := fun w => r (g w.val)
  let p := Function.invFun f ∘ f
  have hf (v : V) : f (merge hx v) = r (g v) := by
    by_cases h : v = a
    · subst v
      simp [f,merge,r]
    simp [f,merge,h]
  have hmem (v : V) : r (g v) ∈ (univ.image p).image f := by
    refine mem_image.mpr ⟨p (merge hx v),mem_image_of_mem _ (mem_univ _),?_⟩
    exact (Function.invFun_eq ⟨merge hx v,rfl⟩).trans (hf v)
  refine ⟨p,fun u v h => ?_,?_⟩
  · simp only [p,Function.comp_apply,hf,h]
  have hl : ((univ.image p).image f).card ≤ (univ.image p).card := card_image_le
  unfold deficit
  split
  next he =>
    have hs : univ.image g ⊆ (univ.image p).image f := by
      intro y hy
      obtain ⟨v,_,rfl⟩ := mem_image.mp hy
      by_cases hv : g v = g a <;> simpa [r,hv,← he] using hmem v
    have := card_le_card hs
    omega
  next =>
    have hs : univ.image g ⊆ insert (g a) ((univ.image p).image f) := by
      intro y hy
      obtain ⟨v,_,rfl⟩ := mem_image.mp hy
      by_cases hh : g v = g a
      · exact mem_insert.mpr (.inl hh)
      exact mem_insert.mpr (.inr (by simpa [r,hh] using hmem v))
    have := (card_le_card hs).trans (card_insert_le _ _)
    omega

/-- A return costs at most one missed pair of sides in the partition test. -/
theorem return_deficit {a : V} {i : I} (hi : U.pos i ≠ a)
    (left : U.pos (U.next.symm i) = a) (right : U.pos (U.next i) = a)
    {x : I → Bool} {b : Bool} (g : V → V)
    (hg : ∀ j, x j = b → g (U.pos j) = g (U.pos (U.next j))) :
    ∃ p : {w : V // w ≠ a} → {w : V // w ≠ a},
      (∀ u v, g u = g v → p (merge hi u) = p (merge hi v)) ∧
      deficit g ≤ deficit p + miss U x i b := by
  obtain ⟨p,hp,hd⟩ := merge_deficit hi g
  refine ⟨p,hp,hd.trans (Nat.add_le_add_left ?_ _)⟩
  unfold miss
  by_cases he : g a = g (U.pos i)
  · simp [he]
  have h₁ : x i ≠ b := fun h => he (by simpa [right] using (hg i h).symm)
  have h₂ : x (U.next.symm i) ≠ b :=
    fun h => he (by simpa [left] using hg (U.next.symm i) h)
  simp [he,h₁,h₂]

variable {L C : Type} [Fintype L] [Fintype C]

/-- The price of identification is at most one sixth of the number of choices.
Only one change rate and one fair bit enter this bound. -/
theorem return_average {a : V} {i : I} (hi : U.pos i ≠ a)
    (left : U.pos (U.next.symm i) = a) (right : U.pos (U.next i) = a)
    {X : L → I → Bool} {b : L → C → Bool}
    (rate : 3 * (∑ r, if Change U (X r) i then 1 else 0) = 2 * Fintype.card L)
    (fair : ∀ r z, 2 * (∑ c, if b r c = z then 1 else 0) = Fintype.card C)
    (g : L → C → V → V)
    (hg : ∀ r c j, X r j = b r c → g r c (U.pos j) = g r c (U.pos (U.next j))) :
    ∃ p : L → C → {w : V // w ≠ a} → {w : V // w ≠ a},
      (∀ r c u v, g r c u = g r c v → p r c (merge hi u) = p r c (merge hi v)) ∧
      6 * (∑ r, ∑ c, deficit (g r c)) ≤
        6 * (∑ r, ∑ c, deficit (p r c)) + Fintype.card L * Fintype.card C := by
  choose p hp hd using fun r c => return_deficit hi left right (g r c) (hg r c)
  refine ⟨p,hp,?_⟩
  have he (r) : 2 * (∑ c, miss U (X r) i (b r c)) +
      (if Change U (X r) i then 1 else 0) * Fintype.card C = Fintype.card C := by
    have hh (c) : miss U (X r) i (b r c) =
        (if Change U (X r) i then 0 else if b r c = !(X r i) then 1 else 0) := by
      cases h : X r i <;> cases k : X r (U.next.symm i) <;>
        cases hb : b r c <;> simp [miss, Change, h, k, hb]
    by_cases hz : Change U (X r) i
    · simp [hh,hz]
    · simpa [hh,hz] using fair r (!(X r i))
  have hh := congrArg (3 * ·) (sum_congr (s₁ := univ) rfl (fun r _ => he r))
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,smul_eq_mul] at hh
  rw [mul_add, ← mul_assoc 3 _ (Fintype.card C), rate] at hh
  have hs := sum_le_sum (s := univ) fun r _ => sum_le_sum (s := univ) fun c _ => hd r c
  simp only [sum_add_distrib] at hs
  simp only [mul_assoc] at hh
  omega

#print axioms return_average

/-- Exact repair on a parallel pair, with no fairness assumption.
Two copies of one side connect the labels on each missed row. -/
theorem return_repair_iff [DecidableEq L] {k : ℕ} (hn : Fintype.card L = 3*k)
    (X Y : Finset L) :
    (∃ A B : Finset L, Disjoint A B ∧ A ∪ B = (X ∪ Y)ᶜ ∧
      X.card + 2 * A.card = 2*k ∧ Y.card + 2 * B.card = 2*k) ↔
    X.card ≤ 2*k ∧ Y.card ≤ 2*k ∧ Even X.card ∧
      (X \ Y).card + (Y \ X).card = 2*k := by
  have hx := card_sdiff_add_card_inter X Y
  have hy := card_sdiff_add_card_inter Y X
  rw [inter_comm] at hy
  have hu := card_union_add_card_inter X Y
  have hc := card_compl (X ∪ Y)
  have hb := card_le_univ (X ∪ Y)
  constructor
  · rintro ⟨A,B,hd,he,ha,hb'⟩
    have ht := card_union_of_disjoint hd
    rw [he] at ht
    exact ⟨by omega,by omega,⟨k - A.card,by omega⟩, by omega⟩
  rintro ⟨ha,hb',⟨a,he⟩,hd⟩
  obtain ⟨A,hs,hA⟩ := exists_subset_card_eq (show k - a ≤ ((X ∪ Y)ᶜ).card by omega)
  have ht := card_sdiff_add_card_eq_card hs
  exact ⟨A,(X ∪ Y)ᶜ \ A, disjoint_sdiff_self_right, union_sdiff_of_subset hs, by omega, by omega⟩

#print axioms return_repair_iff

end
end RailBridge.CapWord
