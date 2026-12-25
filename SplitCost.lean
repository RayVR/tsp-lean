import PaidPath
import CostlySeparation

/-!
# The signed cost of permitted changes

At each split vertex the change retains one specified pair.
At an intact vertex the change can retain any of the three pairs.
If the root test repeats a split, a change at the root can exchange
the two permitted splits.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4} {f : E}
    {C : V → (E → Bool) → ℝ} {x : E → Bool} {m : V → Fin 3}
    {U Y : Finset E} {B : Finset V} {t : V → ℝ}

private theorem root_state_change (a b : Fin 4 → Bool)
    (ha : cutState a ≠ 0) (hs : cutState a ≠ s) (h : cutState b = 0 ∨ cutState b = s) :
    cutState (fun i => a i ^^ b i) ≠ 0 ∧ cutState (fun i => a i ^^ b i) ≠ s := by
  let F (i j k : Bool) : Fin 4 := if i = j then if i = k then 0 else 1 else if i = k then 2 else 3
  have he : ∀ (i j k d e f : Bool) (z : Fin 4), F i j k ≠ 0 → F i j k ≠ z →
      F d e f = 0 ∨ F d e f = z →
      F (i ^^ d) (j ^^ e) (k ^^ f) ≠ 0 ∧ F (i ^^ d) (j ^^ e) (k ^^ f) ≠ z := by
    unfold F
    decide
  exact he (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) s ha hs h

namespace PairCharges
variable (P : PairCharges g u C)

private theorem retained_index (hY : EvenState (P.split m B) Y) (v : V) :
    let a i := decide (i ∈ Y)
    let k := cutState (a ∘ P.d v)
    (v ∈ B ∨ k = 0 ∨ k = (m v).succ) ∧
      ∀ j : Fin 3, (a (P.d v 0) = a (P.d v j.succ) ↔ k = 0 ∨ k = j.succ) := by
  intro a k
  obtain ⟨_,hp,hm⟩ := P.split_even hY
  have he : Even (∑ i, ((a ∘ P.d v) i).toNat) := by
    have hh := hp v
    rwa [← P.star_eq v,sum_image (P.inj v).injOn] at hh
  refine ⟨?_,state_same _ he⟩
  by_cases hv : v ∈ B
  · exact .inl hv
  exact .inr ((state_same _ he (m v)).mp (by simp [a,hm v hv]))

/-- With fixed root edges the state stays the same. A split at the
prohibited pair also permits an exchange of the two repeated states. -/
theorem split_root (hY : EvenState (P.split m B) Y) (hy : Y ⊆ U)
    (hr : univ.image r = star g u)
    (hu : Disjoint U (star g u) ∨
      (u ∉ B ∧ P.d u = r ∧ s = (m u).succ ∧ cutState (x ∘ r) ≠ 0 ∧ cutState (x ∘ r) ≠ s)) :
    let y i := x i ^^ decide (i ∈ Y)
    cutState (y ∘ r) = cutState (x ∘ r) ∨
      s ≠ 0 ∧ cutState (x ∘ r) ≠ 0 ∧ cutState (y ∘ r) ≠ 0 ∧ cutState (y ∘ r) ≠ s := by
  intro y
  rcases hu with hu|⟨hb,he,hs,hx,hx'⟩
  · have hroot (j) : r j ∉ Y := fun hh =>
      disjoint_left.mp hu (hy hh) (hr ▸ mem_image_of_mem _ (mem_univ j))
    left
    rw [show y ∘ r = x ∘ r by ext i; simp [y,hroot]]
  have hh := (P.retained_index hY u).1.resolve_left hb
  rw [he,← hs] at hh
  exact .inr ⟨hs ▸ Fin.succ_ne_zero _,hx,root_state_change _ _ hx hx' hh⟩

variable [Fintype V]

/-- Use all signs of the pair prices. A vertex must be a turn when
one edge is required and another edge is forbidden. At such a vertex
the upper bound can be negative. -/
theorem split_cost (hx : Parity g x) (hY : EvenState (P.split m B) Y)
    (hy : Y ⊆ U) (hf : f ∈ Y)
    (ht : ∀ v, (f ∈ star g v → star g v ⊆ U) → 0 ≤ t v)
    (hb : ∀ v j, v ∈ B ∨ j = m v →
      3 * (∑ k : Fin 3, if k = j then 0 else
        if x (P.d v 0) = x (P.d v k.succ) then -P.a v k else P.a v k) ≤ t v) :
    let y i := x i ^^ decide (i ∈ Y)
    (∑ v, C v y) ≤ (∑ v, C v x) + ∑ v, t v := by
  intro y
  let a i := decide (i ∈ Y)
  have hp : Parity g y := hx.xor (P.split_even hY).2.1
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  obtain ⟨hs,he⟩ := P.retained_index hY v
  change v ∈ B ∨ cutState (a ∘ P.d v) = 0 ∨ cutState (a ∘ P.d v) = (m v).succ at hs
  have hh (k : Fin 3) : a (P.d v 0) = a (P.d v k.succ) ↔
      cutState (a ∘ P.d v) = 0 ∨ cutState (a ∘ P.d v) = k.succ := he k
  rw [P.read _ _ hp,P.read _ _ hx]
  by_cases h : cutState (a ∘ P.d v) = 0
  · have ha (i : Fin 4) : a (P.d v 0) = a (P.d v i) := by
      cases i using Fin.cases with
      | zero => rfl
      | succ k => exact (hh k).mpr (.inl h)
    have h₀ : 0 ≤ t v := by
      apply ht v
      intro hf' e he'
      rw [← P.star_eq] at hf' he'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hf'
      obtain ⟨j,_,rfl⟩ := mem_image.mp he'
      apply hy
      have heq := (ha i).symm.trans (ha j)
      simpa [a,hf] using heq
    refine le_add_of_le_of_nonneg (le_of_eq (sum_congr rfl fun k _ => ?_)) h₀
    change _ * (2 - 3 * diff (x _ ^^ a _) (x _ ^^ a _)) = _
    rw [← ha k.succ]
    simp [diff]
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero h
  have hm : v ∈ B ∨ j = m v :=
    hs.imp_right fun hh => Fin.succ_injective _ (hj.trans (hh.resolve_left h))
  apply sub_le_iff_le_add'.mp
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (hb v j hm)
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change _ * (2 - 3 * diff (x _ ^^ a _) (x _ ^^ a _)) - _ = _
  have heq : a (P.d v 0) = a (P.d v k.succ) ↔ k = j := by
    rw [hh,or_iff_right h,← hj,(Fin.succ_injective _).eq_iff,eq_comm]
  by_cases hk : k = j
  · rw [if_pos hk,← heq.mpr hk]
    simp [diff]
  rw [if_neg hk]
  have hne := mt heq.mp hk
  have hxor : ∀ b c d e : Bool, d ≠ e → ((b ^^ d) = (c ^^ e) ↔ b ≠ c) := by decide
  unfold diff
  simp only [hxor _ _ _ _ hne]
  by_cases he' : x (P.d v 0) = x (P.d v k.succ) <;> simp [he'] <;> ring

#print axioms split_cost
#print axioms split_root
end PairCharges
end
end RailBridge.Paired
