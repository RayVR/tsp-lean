import ChainAverage
import ChainExpose
import ChainCovariance
import InvariantPSD

/-!
A negative square would stay negative after exploration from the marked vertices.
At such a leaf, symmetry forces the square to have zero conditional variance.
-/

namespace TerminalChains
open Finset
open scoped Classical

variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
  {τ : V → V} {p d : ℕ}

private theorem conditional_variance
    (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3)
    (A : Finset V) (hA : ∀ x ∈ A, τ x ∈ A) (hfix : ∀ x, τ x = x → x ∈ A)
    (R : T → Finset (V × V)) (y : T → ℝ) (hR : ∀ i, (R i).card ≤ d)
    (hi : ∀ σ ∈ stabilizer τ A, ∀ U : Finset (V × V),
      tilt R y (sideMoment τ p) (U.image (σ.prodCongr σ)) = tilt R y (sideMoment τ p) U)
    (P : Finset (V × V)) (hb : 2 * (P.card + 2*d) ≤ p)
    (hg : ∀ x ∈ A, Guard τ P x d) :
    sideMoment τ p P * weighted R y (sideMoment τ p) P =
      (tilt R y (sideMoment τ p) P)^2 := by
  let m := sideMoment τ p
  let D := covariance m R y P
  have hr : ∀ S : Finset (V × V), S.card < P.card + 2*d → ∀ u,
      ∑ v, m (insert (u,v) S) = m S :=
    fun _ h => sideMoment_degree hτ ht hV (by omega)
  obtain ⟨h₁,h₂⟩ := covariance_vanish hτ hA p R y hg
  have hz := orbit_zero hτ A hA hfix D d h₁ h₂ (covariance_swap m R y P (sideMoment_swap τ p))
    (fun _ hs => covariance_row y hR hr le_rfl hs)
  let C := m P * weighted R y m P - (tilt R y m P)^2
  have he (σ : stabilizer τ A) :
      ∑ i, y i * D ((R i).image (σ.val.prodCongr σ.val)) = C :=
    covariance_sum R y m σ.val (sideMoment_image (stabilizer_mem.mp σ.property).1 p)
      (hi σ.val σ.property) P
  have ht' : (Fintype.card (stabilizer τ A) : ℝ) * C = 0 := by
    calc
      _ = ∑ _ : stabilizer τ A, C := by rw [sum_const,card_univ,nsmul_eq_mul]
      _ = ∑ σ : stabilizer τ A, ∑ i, y i * D ((R i).image (σ.val.prodCongr σ.val)) :=
        sum_congr rfl fun σ _ => (he σ).symm
      _ = 0 := by
        rw [sum_comm]
        refine sum_eq_zero fun i _ => ?_
        rw [← mul_sum,hz _ (hR i),mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))

/-- The chain moment matrix is positive semidefinite through the stated degree. -/
theorem sideMoment_psd (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hp : 11*((4*d+3)*d+2*d) ≤ p) :
    Localizing.PSD d (sideMoment τ p) := by
  apply InvariantPSD.psd_of_subgroup (symmetry τ) d _
    (fun _ h => sideMoment_image h p)
  intro T inst R y hR A hcard hi
  let m := sideMoment τ p
  let F := weighted R y m
  by_contra! hneg
  have hf : F ∅ < 0 := by
    simpa only [F,m,weighted_eq,empty_union] using hneg
  let B := A ∪ A.image τ ∪ tips τ univ
  have hA : A ⊆ B := subset_trans subset_union_left subset_union_left
  have hB : B.card ≤ 4*d+3 := by
    have h1 := card_union_le (A ∪ A.image τ) (tips τ univ)
    have h2 := card_union_le A (A.image τ)
    have h3 : (A.image τ).card ≤ A.card := card_image_le
    unfold B
    omega
  have ht' (x : V) (hx : τ x = x) : x ∈ B :=
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have hc (x : V) (hx : x ∈ B) : τ x ∈ B := by
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with ha | ha
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem τ ha))
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      rw [hτ u]
      exact hA hu
    rw [(mem_filter.mp h).2]
    exact mem_union_right _ h
  have hbud := Nat.mul_le_mul_right d hB
  have hr : ∀ S : Finset (V × V), S.card < B.card*d+2*d → ∀ u,
      ∑ v, m (insert (u,v) S) = m S := fun _ hs => sideMoment_degree hτ ht hV (by omega)
  obtain ⟨P,hP,hfl,hg⟩ := exists_guard_set τ B d F hf
    (fun S hS => weighted_row hR hr S (by omega))
  have hs : Valid τ P := by
    by_contra hn
    exact hfl.ne (weighted_invalid R y p hn)
  have hpos : 0 < m P := sideMoment_pos hτ ht hV (by omega) hs
  have hinv (σ : Equiv.Perm V) (hσ : σ ∈ stabilizer τ B) (U : Finset (V × V)) :
      tilt R y m (U.image (σ.prodCongr σ)) = tilt R y m U := by
    obtain ⟨h1,h2⟩ := stabilizer_mem.mp hσ
    exact hi σ h1 (fun a ha => h2 a (hA ha)) U
  have he := conditional_variance hτ ht hV B hc ht' R y hR hinv P (by omega) hg
  have hq : 0 ≤ m P * F P := (sq_nonneg _).trans he.ge
  exact not_lt_of_ge hq (mul_neg_of_pos_of_neg hpos hfl)

#print axioms sideMoment_psd

end TerminalChains
