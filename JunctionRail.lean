import RailJunction

/-!
# Edge counts on the two long paths

Each long path has seven segments and six internal vertices.
If the two first flags are different, the symmetric difference has one edge on each segment.
If the two first flags are equal, a connected set touches a minimum of six segments.
Each touched segment then gives a minimum of two to the weighted count.
-/

namespace RailJunction

open Finset RailBridge

private abbrev E' := Fin 12 ⊕ Seg

private def proj : E → E' := Sum.elim Sum.inl (fun x => Sum.inr x.1)

private def ends' : E' → V × V := Sum.elim triangle segment

private lemma ends'_proj (e : E) : ends' (proj e) = ends e := by
  cases e <;> rfl

private lemma connected_proj {X : Finset E} (hc : Connected ends X) :
    Connected ends' (X.image proj) := by
  intro f hf i j
  apply hc f
  intro e he
  simpa [ends'_proj] using hf (proj e) (mem_image_of_mem proj he)

private def railLabel (i : Fin 2) (v : V) : V :=
  if 12 + 6 * i.val ≤ v.val ∧ v.val < 18 + 6 * i.val then v else 0

private def railSegs (i : Fin 2) : Finset E' :=
  univ.image (fun j : Fin 7 => Sum.inr (Sum.inr (i, j)))

private lemma card_image_railLabel (i : Fin 2) :
    (univ.image (railLabel i)).card = 7 := by
  revert i
  decide

private lemma railLabel_outside (i : Fin 2) (e : E') (he : e ∉ railSegs i) :
    railLabel i (ends' e).1 = railLabel i (ends' e).2 := by
  revert i e he
  decide

private lemma card_inter_railSet (X : Finset E) (i : Fin 2) :
    (X ∩ railSet i).card = ∑ j : Fin 7, countSeg X (Sum.inr (i, j)) := by
  let emb : Fin 7 × Bool → E := fun p => Sum.inr (Sum.inr (i, p.1), p.2)
  have hinj : Function.Injective emb := by
    intro p q h
    cases p
    cases q
    simp [emb] at h
    exact Prod.ext h.1 h.2
  have hset : X ∩ railSet i = (univ.filter fun p : Fin 7 × Bool => emb p ∈ X).image emb := by
    ext e
    simp only [mem_inter, railSet, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨heX, p, rfl⟩
      exact ⟨p, heX, rfl⟩
    · rintro ⟨p, heX, rfl⟩
      exact ⟨heX, p, rfl⟩
  rw [hset, card_image_of_injective _ hinj, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

private lemma count_railSet (T S : Finset E) (i : Fin 2) :
    count T S (railSet i) =
      ∑ j : Fin 7, (countSeg T (Sum.inr (i, j)) + 2 * countSeg S (Sum.inr (i, j))) := by
  rw [count, card_inter_railSet, card_inter_railSet, mul_sum, ← sum_add_distrib]

private lemma countSeg_symmDiff_ne {A B : Finset E} {s : Seg} {u v : Bool}
    (ha : countSeg A s = u.toNat) (hb : countSeg B s = v.toNat) (hne : u ≠ v) :
    countSeg (symmDiff A B) s = 1 := by
  cases u <;> cases v
  · exact absurd rfl hne
  · simp only [countSeg, Bool.toNat_false, Bool.toNat_true] at ha hb ⊢
    by_cases h0 : Sum.inr (s, false) ∈ A <;>
    by_cases h1 : Sum.inr (s, true) ∈ A <;>
    by_cases k0 : Sum.inr (s, false) ∈ B <;>
    by_cases k1 : Sum.inr (s, true) ∈ B <;>
    simp_all [Finset.mem_symmDiff]
  · simp only [countSeg, Bool.toNat_false, Bool.toNat_true] at ha hb ⊢
    by_cases h0 : Sum.inr (s, false) ∈ A <;>
    by_cases h1 : Sum.inr (s, true) ∈ A <;>
    by_cases k0 : Sum.inr (s, false) ∈ B <;>
    by_cases k1 : Sum.inr (s, true) ∈ B <;>
    simp_all [Finset.mem_symmDiff]
  · exact absurd rfl hne

private lemma countSeg_symmDiff_eq {A B : Finset E} {s : Seg} {u : Bool}
    (ha : countSeg A s = u.toNat) (hb : countSeg B s = u.toNat) :
    countSeg (symmDiff A B) s = 0 ∨ countSeg (symmDiff A B) s = 2 := by
  cases u
  · simp only [countSeg, Bool.toNat_false] at ha hb ⊢
    by_cases h0 : Sum.inr (s, false) ∈ A <;>
    by_cases h1 : Sum.inr (s, true) ∈ A <;>
    by_cases k0 : Sum.inr (s, false) ∈ B <;>
    by_cases k1 : Sum.inr (s, true) ∈ B <;>
    simp_all [Finset.mem_symmDiff]
  · simp only [countSeg, Bool.toNat_true] at ha hb ⊢
    by_cases h0 : Sum.inr (s, false) ∈ A <;>
    by_cases h1 : Sum.inr (s, true) ∈ A <;>
    by_cases k0 : Sum.inr (s, false) ∈ B <;>
    by_cases k1 : Sum.inr (s, true) ∈ B <;>
    simp_all [Finset.mem_symmDiff]

private lemma countSeg_pos_of_mem {X : Finset E} {s : Seg} {b : Bool}
    (h : Sum.inr (s, b) ∈ X) : 0 < countSeg X s := by
  cases b <;> simp [countSeg, h]

theorem rail_count {A B S : Finset E} {x y : Pattern}
    (ha : Fits A x) (hb : Fits B y)
    (hc : Connected ends (symmDiff A B ∪ S)) (i : Fin 2) :
    (if first x i = first y i then 12 else 7) ≤
      count (symmDiff A B) S (railSet i) := by
  rw [count_railSet]
  by_cases hxy : first x i = first y i
  · rw [if_pos hxy]
    let T := symmDiff A B
    let F := (T ∪ S).image proj
    have hc' : Connected ends' (∅ ∪ F) := by
      simpa [F, T] using connected_proj hc
    have hrank : (univ.image (railLabel i)).card - 1 ≤ (F ∩ railSegs i).card := by
      apply connected_rank_on hc' (railLabel i)
      intro e he
      rcases he with he | he
      · exact False.elim (not_mem_empty e he)
      · exact railLabel_outside i e he
    rw [card_image_railLabel i] at hrank
    let U : Finset (Fin 7) := univ.filter fun j : Fin 7 => Sum.inr (Sum.inr (i, j)) ∈ F
    have hFU : F ∩ railSegs i = U.image (fun j : Fin 7 => (Sum.inr (Sum.inr (i, j)) : E')) := by
      ext e
      simp only [mem_inter, railSegs, mem_image, mem_univ, true_and, U, mem_filter]
      constructor
      · rintro ⟨heF, j, rfl⟩
        exact ⟨j, heF, rfl⟩
      · rintro ⟨j, heF, rfl⟩
        exact ⟨heF, j, rfl⟩
    have hinj : Function.Injective (fun j : Fin 7 => (Sum.inr (Sum.inr (i, j)) : E')) := by
      intro j₁ j₂ h
      simpa using h
    have hUcard : 6 ≤ U.card := by
      rw [hFU, card_image_of_injective _ hinj] at hrank
      omega
    have hterm : ∀ j ∈ U, 2 ≤ countSeg T (Sum.inr (i, j)) + 2 * countSeg S (Sum.inr (i, j)) := by
      intro j hj
      have hjF : Sum.inr (Sum.inr (i, j)) ∈ F := (mem_filter.mp hj).2
      obtain ⟨e, heTS, hpe⟩ := mem_image.mp hjF
      cases e with
      | inl k => simp [proj] at hpe
      | inr p =>
        rcases p with ⟨s, b⟩
        have hs : s = Sum.inr (i, j) := by simpa [proj] using hpe
        subst hs
        rcases mem_union.mp heTS with heT | heS
        · have hpos : 0 < countSeg T (Sum.inr (i, j)) := countSeg_pos_of_mem heT
          have heq : countSeg T (Sum.inr (i, j)) = 0 ∨ countSeg T (Sum.inr (i, j)) = 2 :=
            countSeg_symmDiff_eq (ha.2.2 i j) (by simpa [hxy] using hb.2.2 i j)
          rcases heq with h0 | h2 <;> omega
        · have hpos : 0 < countSeg S (Sum.inr (i, j)) := countSeg_pos_of_mem heS
          omega
    calc
      12 = 2 * 6 := by norm_num
      _ ≤ 2 * U.card := Nat.mul_le_mul_left 2 hUcard
      _ = ∑ _j ∈ U, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ U, (countSeg T (Sum.inr (i, j)) + 2 * countSeg S (Sum.inr (i, j))) :=
        sum_le_sum hterm
      _ ≤ ∑ j : Fin 7, (countSeg T (Sum.inr (i, j)) + 2 * countSeg S (Sum.inr (i, j))) :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · rw [if_neg hxy]
    have hterm : ∀ j : Fin 7,
        1 ≤ countSeg (symmDiff A B) (Sum.inr (i, j)) + 2 * countSeg S (Sum.inr (i, j)) := by
      intro j
      have hne : (if j.val % 2 = 0 then first x i else !(first x i)) ≠
          (if j.val % 2 = 0 then first y i else !(first y i)) := by
        split_ifs <;> simp [hxy]
      have h1 := countSeg_symmDiff_ne (ha.2.2 i j) (hb.2.2 i j) hne
      omega
    calc
      7 = ∑ _j : Fin 7, 1 := by simp
      _ ≤ ∑ j : Fin 7, (countSeg (symmDiff A B) (Sum.inr (i, j)) +
          2 * countSeg S (Sum.inr (i, j))) :=
        sum_le_sum fun j _ => hterm j

#print axioms rail_count

end RailJunction
