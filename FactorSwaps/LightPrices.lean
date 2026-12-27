import FactorSwaps.SmallRows

/-!
# Vertex charges on parts of one, two or three vertices

Each factor that uses a port pays zero for a component without large parts.
If it omits a free edge in the part, it pays at most twelve units.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

open scoped Classical

def lightFee (g : E → V × V) (D : Finset E) (k : E → Fin 4) (v : V) : ℕ :=
  12 * extra (portsTo g (large g D) v).card + ∑ i : Duo, smallFee g D (factor k i) v

def allowance (s : ℕ) : ℕ := if s ≤ 1 then 105 else if s = 2 then 96 else 92

private theorem port_limit (hg : Quartic g) (hs : 2 ≤ (cell g D v).card) :
    (portsTo g (large g D) v).card ≤ 3 := by
  have hsub : {v} ⊂ cell g D v := Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr (mem_cell _ _ _),fun h => by rw [← h,card_singleton] at hs; omega⟩
  have hj := (mem_clusters.mp (cell_mem g D v)).2.2.1
  obtain ⟨e,he,ha⟩ := not_disjoint_iff.mp (joins_iff_cut.mp hj {v} (singleton_nonempty _) hsub)
  have hstar : e ∈ star g v := by
    have h := (mem_inter.mp ha).2
    simpa [Paired.star] using h
  have hlt : portsTo g (large g D) v ⊂ star g v :=
    ⟨inter_subset_right,fun h => (mem_border.mp (mem_inter.mp (h hstar)).1)
      (large_closed g D e he)⟩
  have h := card_lt_card hlt
  rw [hg.degree] at h
  omega

private theorem avoids_bound (hp : Proper g k) (hv : v ∉ large g D) :
    ∑ i : Duo, smallFee g D (factor k i) v ≤
      (4 - (portsTo g (large g D) v).card).choose 2 * 20 := by
  let P := portsTo g (large g D) v
  let S := P.image k
  have hc : S.card = P.card := card_image_of_injOn (ports_inj hp _ _)
  have h (i : Duo) : smallFee g D (factor k i) v ≤ if Disjoint i.val S then 20 else 0 := by
    split
    · exact (fee_le _ _ _ _).trans (lengthFee_le _)
    next hn => exact (fee_vanishes hv hn).le
  have ht := sum_le_sum (s := univ) fun i _ => h i
  rw [← sum_filter,sum_const,smul_eq_mul,omit_colors,hc] at ht
  exact ht

private theorem free_edge_bound (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (hv : v ∉ large g D) (hs : 2 ≤ (cell g D v).card)
    (hn : (portsTo g (large g D) v).card ≤ 1) :
    lightFee g D k v ≤ if (portsTo g (large g D) v).card = 0 then 96 else 88 := by
  let P := portsTo g (large g D) v
  let S := P.image k
  have hc : S.card = P.card := card_image_of_injOn (ports_inj hp _ _)
  have hx := selected_connected_edges (mem_clusters.mp (cell_mem g D v)).1
    (mem_clusters.mp (cell_mem g D v)).2.2.1
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (D ∩ inside g (cell g D v)).card by omega)
  let T := insert (k e) S
  have h (i : Duo) : smallFee g D (factor k i) v + 8 * (if Disjoint i.val T then 1 else 0) ≤
      if Disjoint i.val S then 20 else 0 := by
    by_cases hT : Disjoint i.val T
    · have hS : Disjoint i.val S := hT.mono_right (subset_insert _ _)
      have hn' : e ∉ factor k i := fun hi =>
        disjoint_left.mp hT (mem_factor.mp hi) (mem_insert_self _ _)
      have hb := free_discount hg (factor_two hl hp i) (mem_inter.mp he).2 hn'
      rw [if_pos hT,if_pos hS]
      omega
    rw [if_neg hT,mul_zero,add_zero]
    split
    · exact (fee_le _ _ _ _).trans (lengthFee_le _)
    next hn' => exact (fee_vanishes hv hn').le
  have ht := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← mul_sum,← card_filter,omit_colors,← sum_filter,
    sum_const,smul_eq_mul,omit_colors,hc] at ht
  have hT : T.card ≤ P.card + 1 := by rw [← hc]; exact card_insert_le _ _
  unfold lightFee extra
  change P.card ≤ 1 at hn
  change 12 * (3 * P.card - 2 * (P.card - 2)) + _ ≤ if P.card = 0 then 96 else 88
  have hmono := Nat.choose_le_choose 2 (show 4 - (P.card + 1) ≤ 4 - T.card by omega)
  interval_cases hP : P.card <;> norm_num [hP,Nat.choose] at ht hmono ⊢ <;> omega

private theorem three_free (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (hs : (cell g D v).card = 3) :
    ∑ i : Duo, smallFee g D (factor k i) v ≤ 80 := by
  let A := cell g D v
  have hx := selected_connected_edges (mem_clusters.mp (cell_mem g D v)).1
    (mem_clusters.mp (cell_mem g D v)).2.2.1
  have h2 : 2 ≤ (inside g A).card := by
    have h := card_le_card (inter_subset_right : D ∩ inside g A ⊆ inside g A)
    unfold A at *
    omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (inside g A).card by omega)
  have h1 : (edges k (k e) ∩ inside g A).card < (inside g A).card := by
    have hh := degree_one hl hp (k e) A
    change A.card = 3 at hs
    omega
  obtain ⟨f,hf,hf'⟩ := exists_mem_not_mem_of_card_lt_card h1
  have hne : k e ≠ k f := fun h =>
    hf' (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.symm⟩,hf⟩)
  have h (i : Duo) : smallFee g D (factor k i) v ≤
      12 + 8 * (if k e ∈ i.val ∧ k f ∈ i.val then 1 else 0) := by
    split
    · exact (fee_le _ _ _ _).trans (lengthFee_le _)
    next hn =>
      rw [mul_zero,add_zero]
      by_cases h' : k e ∈ i.val
      · exact free_discount hg (factor_two hl hp i) hf fun hi => hn ⟨h',mem_factor.mp hi⟩
      exact free_discount hg (factor_two hl hp i) he fun hi => h' (mem_factor.mp hi)
  have ht := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,duo_card,← mul_sum,
    ← card_filter,use_two hne] at ht
  exact ht

private theorem many_ports (hg : Quartic g) (hp : Proper g k) (hv : v ∉ large g D)
    (h : 1 ≤ (portsTo g (large g D) v).card) :
    lightFee g D k v ≤ if (portsTo g (large g D) v).card = 4 ∨
        (portsTo g (large g D) v).card = 1 then 96 else 92 := by
  have hb := avoids_bound hp hv
  have h4 := ports_le hg (large g D) v
  unfold lightFee extra
  generalize (portsTo g (large g D) v).card = n at *
  generalize (∑ i : Duo, smallFee g D (factor k i) v) = s at *
  interval_cases n <;> norm_num [Nat.choose] at hb ⊢ <;> omega

private theorem nontrivial_light (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hG : Girth g 6) (hp : Proper g k) (hv : v ∉ large g D) (hs : 2 ≤ (cell g D v).card) :
    lightFee g D k v ≤ allowance (cell g D v).card := by
  have h3 := port_limit hg hs
  have h4 := mt in_large.mpr hv
  have h92 : 92 ≤ allowance (cell g D v).card := by unfold allowance; split_ifs <;> decide
  by_cases h : 2 ≤ (portsTo g (large g D) v).card
  · have hm := many_ports hg hp hv (by omega)
    rw [if_neg (by omega)] at hm
    exact hm.trans h92
  have hf := free_edge_bound hG hl hp hv hs (by omega)
  split at hf
  · rename_i hn
    by_cases ht : (cell g D v).card = 2
    · simpa [allowance,ht] using hf
    have hh := three_free hG hl hp (show (cell g D v).card = 3 by omega)
    unfold lightFee extra
    rw [hn]
    omega
  omega

theorem light_sum (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hG : Girth g 6)
    (hv : v ∉ large g D) :
    ∑ k : Coloring g, lightFee g D k.val v ≤ Fintype.card (Coloring g) *
      allowance (cell g D v).card := by
  by_cases h : 2 ≤ (cell g D v).card
  · have ht := sum_le_sum (s := univ) fun (k : Coloring g) _ =>
      nontrivial_light hg hl hG k.property hv h
    rwa [sum_const,smul_eq_mul,card_univ] at ht
  rw [allowance,if_pos (by omega),mul_comm]
  by_cases h₀ : (portsTo g (large g D) v).card = 0
  · refine le_trans ?_ (hG.six_fee hl v)
    exact sum_le_sum fun k _ => by
      simp only [lightFee,h₀,extra,mul_zero,Nat.zero_sub,tsub_zero,zero_add]
      exact sum_le_sum fun i _ => fee_le _ _ _ _
  have ht := sum_le_sum (s := univ) fun (k : Coloring g) _ =>
    many_ports hg k.property hv (by omega)
  rw [sum_const,smul_eq_mul,card_univ] at ht
  refine ht.trans ?_
  rw [mul_comm 105]
  apply Nat.mul_le_mul_left
  split <;> decide

#print axioms light_sum

end
end RailBridge.FactorSwap
