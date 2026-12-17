import ParityPrice
import CopyCost

/-!
# A bound for arbitrary vertex copies

The parity correction uses a set D of vertices.
Two of their prices can be arbitrary.
For each other vertex, measure the distance from two times its price to a natural number.
Subtract these distances before the last ceiling operation.
-/

namespace OddMatching
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {x : V → V → ℝ}

private theorem copy_card (D S : Finset V) (v : V) (hv : v ∈ D) :
    (copySet v S).card + ((D.erase v).image some ∩ copySet v S).card =
      S.card + (D ∩ S).card := by
  have heq : (D.erase v).image some ∩ copySet v S = ((D.erase v) ∩ S).image some := by
    ext a
    cases a <;> simp [copySet, and_assoc]
  rw [heq, card_image_of_injective _ (Option.some_injective V), copySet_card]
  rw [← filter_mem_eq_inter,← filter_mem_eq_inter,card_filter,card_filter,
    ← add_sum_erase D _ hv, add_assoc]

/-- The sum can omit the residues of two copied vertices. -/
theorem round_copies (hx : SubtourFeasible x) (c : V → V → ℕ)
    (hs : ∀ a b, c a b = c b a) (hz : ∀ a, c a a = 0)
    (p : V → ℝ) (S : I → Finset V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ a b, a ≠ b →
      p a + p b + (∑ i, w i * delta (S i) a b) ≤ (c a b : ℝ))
    (D : Finset V) (hn : Even (Fintype.card V + D.card))
    (ho : ∀ i, Odd ((S i).card + (D ∩ S i).card))
    (B : Finset V) (hb : B ⊆ D) (hd : D.card ≤ B.card + 2)
    (r : V → ℕ) :
    (⌈2 * (∑ v, p v) + 2 * (∑ i, w i) - ∑ v ∈ B, |2 * p v - r v|⌉ : ℝ) ≤
      objective (fun a b => (c a b : ℝ)) x := by
  generalize hsize : B.card = n
  induction n generalizing V with
  | zero =>
    have hB := card_eq_zero.mp hsize
    subst B
    simp only [card_empty, zero_add] at hd
    simp only [sum_empty, sub_zero]
    exact round_small hx c hs hz p S w hw h D hd hn ho
  | succ n ih =>
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < B.card)
    obtain ⟨y,d,q,hy,hd',hd0,hq,hp,hsum,hobj⟩ :=
      copy_cost hx c hs hz p S w h v (r v)
    let D' := (D.erase v).image some
    let B' := (B.erase v).image some
    have hD : D'.card + 1 = D.card := by
      rw [show D' = (D.erase v).image some by rfl,
        card_image_of_injective _ (Option.some_injective V),card_erase_add_one (hb hv)]
    have hB : B'.card + 1 = B.card := by
      rw [show B' = (B.erase v).image some by rfl,
        card_image_of_injective _ (Option.some_injective V),card_erase_add_one hv]
    have hsub : B' ⊆ D' := image_mono some (erase_subset_erase v hb)
    have hn' : Even (Fintype.card (Option V) + D'.card) := by
      rwa [Fintype.card_option, show Fintype.card V + 1 + D'.card =
        Fintype.card V + D.card by omega]
    have hodd (i : I) : Odd ((copySet v (S i)).card + (D' ∩ copySet v (S i)).card) := by
      rw [copy_card _ _ v (hb hv)]
      exact ho i
    let r' (a : Option V) := r (a.getD v)
    have hrec := ih hy d hd' hd0 q (fun i => copySet v (S i)) hp D' hn' hodd
      B' hsub (by omega) r' (by omega)
    have heq : 2 * (∑ a, q a) + 2 * (∑ i, w i) - ∑ a ∈ B', |2 * q a - r' a| =
        2 * (∑ a, p a) + 2 * (∑ i, w i) - (∑ a ∈ B, |2 * p a - r a|) + r v := by
      rw [hsum, show B' = (B.erase v).image some by rfl,
        sum_image (Option.some_injective V).injOn,← add_sum_erase B _ hv]
      simp only [hq,r',Option.getD_some]
      ring
    rw [heq,Int.ceil_add_natCast,Int.cast_add,Int.cast_natCast,hobj] at hrec
    exact le_of_add_le_add_right hrec

#print axioms round_copies
end
end OddMatching
