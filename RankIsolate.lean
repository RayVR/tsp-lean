import FirstPairs
import MissedRank

/-!
# Rank bound for one exception vertex

Each state connects all vertices with at most one exception.
The weight bounds on each vertex and on all exceptions give `RankBound`.
-/

namespace RailBridge
open Finset

private theorem state_rank_le {U E : Type} [Fintype U] [Nonempty U] [DecidableEq U]
    {g : E → U × U} {S : Finset E} (b : Option U) (h f : U → U)
    (hfS : ∀ e ∈ S, f (g e).1 = f (g e).2)
    (hfh : ∀ u v, h u = h v → f u = f v)
    (hc : ∀ z : U → Bool, (∀ e ∈ S, z (g e).1 = z (g e).2) →
      ∀ u v, b ≠ some u → b ≠ some v → z u = z v) :
    (univ.image f).card - 1 ≤
      ∑ u ∈ univ.filter (fun u => ∀ v, h v = h u → v = u), if b = some u then 1 else 0 := by
  let A : Finset U := univ.filter fun v => b ≠ some v
  have hfeq : ∀ u ∈ A, ∀ v ∈ A, f u = f v := by
    intro u hu v hv
    let z : U → Bool := fun x => decide (f u = f x)
    have hz := hc z (fun e he => by simp [z, hfS e he]) u v
      (mem_filter.mp hu).2 (mem_filter.mp hv).2
    have hzu : z u = true := by simp [z]
    simpa [z, hzu] using hz.symm
  have hmiss := missed_parts_rank h f A hfh hfeq
  have hle : (univ.image f).card - 1 ≤
      ((univ.image h).filter fun j => Disjoint (univ.filter fun v => h v = j) A).card :=
    Nat.le_trans (Nat.le_add_right _ _) hmiss
  refine hle.trans ?_
  cases hb : b with
  | none =>
      have hempty : ((univ.image h).filter fun j =>
          Disjoint (univ.filter fun v => h v = j) A) = ∅ := by
        rw [filter_eq_empty_iff]
        intro j hj hd
        obtain ⟨v, -, rfl⟩ := mem_image.mp hj
        exact disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ v, rfl⟩)
          (mem_filter.mpr ⟨mem_univ v, by simp [hb]⟩)
      simp [hempty]
  | some u =>
      have hsub : ∀ j ∈ (univ.image h).filter (fun j => Disjoint (univ.filter fun v => h v = j) A),
          j = h u ∧ ∀ v, h v = h u → v = u := by
        intro j hj
        obtain ⟨hjimg, hd⟩ := mem_filter.mp hj
        have honly : ∀ v, h v = j → v = u := fun v hv => by
          by_contra hne
          have hvA : v ∈ A := mem_filter.mpr ⟨mem_univ v, by simp [hb, Ne.symm hne]⟩
          exact disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ v, hv⟩) hvA
        obtain ⟨v, -, hv⟩ := mem_image.mp hjimg
        have hvu : v = u := honly v hv
        subst hvu
        exact ⟨hv.symm, fun w hw => honly w (hw.trans hv)⟩
      by_cases hu : ∀ v, h v = h u → v = u
      · have hcard : ((univ.image h).filter fun j =>
            Disjoint (univ.filter fun v => h v = j) A).card ≤ ({h u} : Finset U).card :=
          card_le_card fun j hj => mem_singleton.mpr (hsub j hj).1
        rw [card_singleton] at hcard
        refine hcard.trans ?_
        have huD : u ∈ univ.filter (fun u => ∀ v, h v = h u → v = u) :=
          mem_filter.mpr ⟨mem_univ u, hu⟩
        rw [show (∑ x ∈ univ.filter (fun u => ∀ v, h v = h u → v = u),
            if some u = some x then 1 else 0) =
            ∑ x ∈ univ.filter (fun u => ∀ v, h v = h u → v = u),
            if u = x then 1 else 0 by simp, sum_ite_eq, if_pos huD]
      · have hempty : ((univ.image h).filter fun j =>
            Disjoint (univ.filter fun v => h v = j) A) = ∅ := by
          rw [filter_eq_empty_iff]
          intro j hj
          exact fun hd => hu (hsub j (mem_filter.mpr ⟨hj, hd⟩)).2
        simp [hempty]

variable {I U E : Type} [Fintype I] [Fintype U] [Nonempty U] [DecidableEq U]
    {g : E → U × U} {S : I → Finset E} {p : I → ℝ} {t : ℝ}

/-- If each state has a maximum of one exception vertex, the vertex bounds give `RankBound`. -/
theorem rank_of_one_exception (b : I → Option U) (hp : ∀ i, 0 ≤ p i) (ht : 0 ≤ t)
    (hone : ∀ u, (∑ i, if b i = some u then p i else 0) ≤ t)
    (hall : (∑ i, if b i = none then 0 else p i) ≤ (((Fintype.card U - 1 : ℕ) : ℝ) * t))
    (hc : ∀ i (z : U → Bool), (∀ e ∈ S i, z (g e).1 = z (g e).2) →
      ∀ u v, b i ≠ some u → b i ≠ some v → z u = z v) :
    RankBound g S p t := by
  refine RankBound.of_vertex fun h f hfS hfh => ?_
  let D : Finset U := univ.filter fun u => ∀ v, h v = h u → v = u
  have hstep (i : I) :
      p i * (((univ.image (f i)).card - 1 : ℕ) : ℝ) ≤
        ∑ u ∈ D, if b i = some u then p i else 0 := by
    have hr := state_rank_le (b i) h (f i) (hfS i) (hfh i) (hc i)
    have hmul : p i * (((univ.image (f i)).card - 1 : ℕ) : ℝ) ≤
        p i * ((∑ u ∈ D, if b i = some u then (1 : ℕ) else 0 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (hp i)
    refine hmul.trans_eq ?_
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  by_cases hD : D = univ
  · have hinj : Function.Injective h := fun u v huv => by
      have hv : v ∈ D := hD.symm ▸ mem_univ v
      exact (mem_filter.mp hv).2 u huv
    have hcard : (univ.image h).card = Fintype.card U := by
      rw [card_image_of_injective univ hinj, card_univ]
    rw [hcard]
    refine (sum_le_sum fun i _ => (hstep i).trans_eq ?_).trans hall
    rw [hD]
    cases b i with
    | none => simp
    | some u =>
        simp [sum_ite_eq]
  · have hDcard : D.card ≤ (univ.image h).card - 1 := by
      have hex : ∃ w : U, w ∉ D := by
        by_contra hnot
        push_neg at hnot
        exact hD (eq_univ_of_forall hnot)
      obtain ⟨w, hw⟩ := hex
      rw [← card_erase_of_mem (mem_image_of_mem h (mem_univ w))]
      refine card_le_card_of_injOn h (fun u hu => ?_) (fun u₁ _ u₂ hu₂ heq => ?_)
      · refine mem_erase.mpr ⟨fun heq => hw ?_, mem_image_of_mem h (mem_univ u)⟩
        have hwu : w = u := (mem_filter.mp hu).2 w heq.symm
        exact hwu ▸ hu
      · exact (mem_filter.mp hu₂).2 u₁ heq
    calc
      ∑ i, p i * (((univ.image (f i)).card - 1 : ℕ) : ℝ)
        ≤ ∑ i, ∑ u ∈ D, if b i = some u then p i else 0 := sum_le_sum fun i _ => hstep i
      _ = ∑ u ∈ D, ∑ i, if b i = some u then p i else 0 := sum_comm
      _ ≤ ∑ _u ∈ D, t := sum_le_sum fun u _ => hone u
      _ = (D.card : ℝ) * t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (((univ.image h).card - 1 : ℕ) : ℝ) * t :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hDcard) ht

#print axioms rank_of_one_exception

end RailBridge
