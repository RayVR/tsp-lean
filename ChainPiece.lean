import ChainWeights

/-!
# Lower bounds on a handle piece

Each handle piece is the sum of the cut weight of its triangle and its three port edges.
If the weight of a piece is less than one, all six vertices are on one side.
If the weight of a piece is less than two and all ports are on one side, all triangle vertices are on that side.
-/

namespace CliqueChain
open Finset FractionalCuts CutObjectives

variable {h : ℕ}

private lemma delta_self (S : Finset (City h)) (u : City h) : delta S u u = 0 := by
  simp [delta]

private lemma delta_eq_one_of_not_iff (S : Finset (City h)) (u v : City h)
    (hne : ¬ (u ∈ S ↔ v ∈ S)) : delta S u v = 1 := by
  unfold delta
  rw [if_pos]
  intro heq
  exact hne (by simpa using heq)

private lemma iff_of_delta_lt_one (S : Finset (City h)) (u v : City h)
    (hlt : delta S u v < 1) : u ∈ S ↔ v ∈ S := by
  by_contra hne
  linarith [delta_eq_one_of_not_iff S u v hne]

private lemma tri_eq (S : Finset (City h)) (i : Fin h) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      delta S (.inl (i, a)) (.inl (i, b)) * point (.inl (i, a)) (.inl (i, b))) / 2 =
    (delta S (.inl (i, 0)) (.inl (i, 1)) + delta S (.inl (i, 0)) (.inl (i, 2)) +
      delta S (.inl (i, 1)) (.inl (i, 2))) / 2 := by
  have h10 := delta_symm S (.inl (i, 1)) (.inl (i, 0))
  have h20 := delta_symm S (.inl (i, 2)) (.inl (i, 0))
  have h21 := delta_symm S (.inl (i, 2)) (.inl (i, 1))
  simp [Fin.sum_univ_three, point, h10, h20, h21]
  ring

private lemma tri_nonneg (S : Finset (City h)) (i : Fin h) :
    0 ≤ (∑ a : Fin 3, ∑ b : Fin 3,
      delta S (.inl (i, a)) (.inl (i, b)) * point (.inl (i, a)) (.inl (i, b))) / 2 := by
  rw [tri_eq]
  have h01 := delta_nonneg S (.inl (i, 0)) (.inl (i, 1))
  have h02 := delta_nonneg S (.inl (i, 0)) (.inl (i, 2))
  have h12 := delta_nonneg S (.inl (i, 1)) (.inl (i, 2))
  linarith

private lemma delta_le_tri_sum (S : Finset (City h)) (x y z : City h) :
    delta S x y ≤ (delta S x y + delta S x z + delta S y z) / 2 := by
  have htri := delta_triangle S x z y
  rw [delta_symm S z y] at htri
  linarith

private lemma delta_le_tri (S : Finset (City h)) (i : Fin h) (a b : Fin 3) :
    delta S (.inl (i, a)) (.inl (i, b)) ≤
      (∑ x : Fin 3, ∑ y : Fin 3,
        delta S (.inl (i, x)) (.inl (i, y)) * point (.inl (i, x)) (.inl (i, y))) / 2 := by
  rw [tri_eq]
  have h01 := delta_le_tri_sum S (.inl (i, 0)) (.inl (i, 1)) (.inl (i, 2))
  have h02 := delta_le_tri_sum S (.inl (i, 0)) (.inl (i, 2)) (.inl (i, 1))
  have h12 := delta_le_tri_sum S (.inl (i, 1)) (.inl (i, 2)) (.inl (i, 0))
  have hs01 := delta_symm S (.inl (i, 1)) (.inl (i, 0))
  have hs02 := delta_symm S (.inl (i, 2)) (.inl (i, 0))
  have hs12 := delta_symm S (.inl (i, 2)) (.inl (i, 1))
  have hnn01 := delta_nonneg S (.inl (i, 0)) (.inl (i, 1))
  have hnn02 := delta_nonneg S (.inl (i, 0)) (.inl (i, 2))
  have hnn12 := delta_nonneg S (.inl (i, 1)) (.inl (i, 2))
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    ((try rw [delta_self]); linarith)

/-- Each handle piece has a cut weight of zero or more. -/
theorem piece_nonneg (S : Finset (City h)) (i : Fin h) : 0 ≤ piece S i := by
  unfold piece
  have htri := tri_nonneg S i
  have hspokes : 0 ≤ ∑ a : Fin 3, delta S (.inl (i, a)) (.inr (port i a)) :=
    sum_nonneg fun a _ => delta_nonneg S _ _
  linarith

/-- If the weight of a piece is less than one, all six vertices are on one side. -/
theorem piece_small (S : Finset (City h)) (i : Fin h) (hlt : piece S i < 1) :
    ∀ a : Fin 3,
      (Sum.inl (i, a) ∈ S ↔ Sum.inr (port i 1) ∈ S) ∧
      (Sum.inr (port i a) ∈ S ↔ Sum.inr (port i 1) ∈ S) := by
  have htri_nn := tri_nonneg S i
  have hspokes_nn : 0 ≤ ∑ b : Fin 3, delta S (.inl (i, b)) (.inr (port i b)) :=
    sum_nonneg fun b _ => delta_nonneg S _ _
  have hspoke (b : Fin 3) : Sum.inl (i, b) ∈ S ↔ Sum.inr (port i b) ∈ S := by
    apply iff_of_delta_lt_one
    have hle : delta S (.inl (i, b)) (.inr (port i b)) ≤
        ∑ c : Fin 3, delta S (.inl (i, c)) (.inr (port i c)) :=
      single_le_sum (f := fun c : Fin 3 => delta S (.inl (i, c)) (.inr (port i c)))
        (fun c _ => delta_nonneg S _ _) (mem_univ b)
    unfold piece at hlt
    linarith
  have htri (b : Fin 3) : Sum.inl (i, b) ∈ S ↔ Sum.inl (i, 1) ∈ S := by
    apply iff_of_delta_lt_one
    have hle := delta_le_tri S i b 1
    unfold piece at hlt
    linarith
  intro a
  have h1 := hspoke 1
  have ha := htri a
  have hsa := hspoke a
  exact ⟨ha.trans h1, hsa.symm.trans (ha.trans h1)⟩

/-- For a weight less than two, the triangle must be on the same side as the three ports. -/
theorem piece_middle (S : Finset (City h)) (i : Fin h) (hlt : piece S i < 2)
    (he : ∀ a : Fin 3, Sum.inr (port i a) ∈ S ↔ Sum.inr (port i 1) ∈ S) :
    ∀ a : Fin 3, Sum.inl (i, a) ∈ S ↔ Sum.inr (port i 1) ∈ S := by
  intro a
  by_contra hne
  have hda : delta S (.inl (i, a)) (.inr (port i a)) = 1 :=
    delta_eq_one_of_not_iff S _ _ fun h => hne (h.trans (he a))
  by_cases hsame : ∀ b : Fin 3, Sum.inl (i, b) ∈ S ↔ Sum.inl (i, a) ∈ S
  · have hall : ∑ b : Fin 3, delta S (.inl (i, b)) (.inr (port i b)) = 3 := by
      have hterm : ∀ b : Fin 3, delta S (.inl (i, b)) (.inr (port i b)) = 1 := fun b =>
        delta_eq_one_of_not_iff S _ _ fun h => hne (((hsame b).symm.trans h).trans (he b))
      simp [hterm]
    have htri_nn := tri_nonneg S i
    unfold piece at hlt
    linarith
  · obtain ⟨b, hb⟩ := not_forall.mp hsame
    have hdb : delta S (.inl (i, b)) (.inl (i, a)) = 1 :=
      delta_eq_one_of_not_iff S _ _ hb
    have htri : 1 ≤ (∑ x : Fin 3, ∑ y : Fin 3,
        delta S (.inl (i, x)) (.inl (i, y)) * point (.inl (i, x)) (.inl (i, y))) / 2 := by
      have hle := delta_le_tri S i b a
      linarith
    have hspoke : 1 ≤ ∑ c : Fin 3, delta S (.inl (i, c)) (.inr (port i c)) := by
      have hle : delta S (.inl (i, a)) (.inr (port i a)) ≤
          ∑ c : Fin 3, delta S (.inl (i, c)) (.inr (port i c)) :=
        single_le_sum (f := fun c : Fin 3 => delta S (.inl (i, c)) (.inr (port i c)))
          (fun c _ => delta_nonneg S _ _) (mem_univ a)
      linarith
    unfold piece at hlt
    linarith

#print axioms piece_nonneg
#print axioms piece_small
#print axioms piece_middle

end CliqueChain
