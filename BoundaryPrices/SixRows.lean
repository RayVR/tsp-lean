import BoundaryPrices.Interior

/-!
# A common one-sixth repair budget for six boundary choices

The initial partial rows need only parity and visibility.
The bound pays for connectivity after those local requirements hold.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S X Y : Finset V} {T U : Finset E}
    [Fintype V] {I : Type} {u : V}

/-- For one visible row of each type, each internal edge serves at most one row.
A type specifies the minority pair. The colors can differ between rows. -/
theorem Triples.six_rows (h3 : ThreeInside g S) (ht : Triples g S T U)
    (hu : u ∉ S) (a : I → E) (z : I → Row E) (b : I → Bool)
    (ha : ∀ i, a i ∈ T ∪ U)
    (hd : ∀ i, CleanSix g u S (z i)) (hl : ∀ i, Local g u S (z i))
    (hc : ∀ i, color (z i).x (b i) ∩ border g S = major T U (a i))
    (hi : Function.Injective a) :
    ∃ H : I → Finset E, (∀ i, (H i).card ≤ 1 ∧ H i ⊆ inside g S ∧
      Interior g S ((z i).addEdges (H i))) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) := by
  classical
  let D := {i // ¬ Interior g S (z i)}
  choose X hX hfix using (fun i : D =>
    (hl i.val).exits hu (hd i.val) ht (ha i.val) (hc i.val) i.property)
  obtain ⟨f,hf,he⟩ := ht.distinct h3 (fun i : D => a i.val)
    (fun _ _ h => Subtype.ext (hi h)) (fun _ => ha _) X hX
  let H (i : I) := if h : Interior g S (z i) then (∅ : Finset E) else {f ⟨i,h⟩}
  refine ⟨H,fun i => ?_,?_⟩
  · unfold H
    split_ifs with h
    · simpa [Row.addEdges] using h
    refine ⟨by simp,singleton_subset_iff.mpr ?_,hfix ⟨i,h⟩ _ (he _)⟩
    exact (mem_inter.mp (he ⟨i,h⟩)).1
  intro i j hne
  unfold H
  split_ifs <;> simp
  exact fun h => hne (congrArg Subtype.val (hf h)).symm

#print axioms Triples.six_rows

variable [Fintype I]

/-- The capacity result also holds for arbitrary real mixtures of visible rows.
Each minority pair has mass at most one sixth. -/
theorem Triples.route (h3 : ThreeInside g S) (ht : Triples g S T U)
    (hu : u ∉ S) (a : I → E) (z : I → Row E) (b : I → Bool)
    (ha : ∀ i, a i ∈ T ∪ U)
    (hd : ∀ i, CleanSix g u S (z i)) (hl : ∀ i, Local g u S (z i))
    (hc : ∀ i, color (z i).x (b i) ∩ border g S = major T U (a i))
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ e ∈ T ∪ U, (∑ i ∈ univ.filter (fun i => a i = e), p i) ≤ 1/6) :
    Routed p (fun _ : Unit => 1) (fun i _ => Interior g S (z i))
      (fun i _ e => e ∈ inside g S ∧ Interior g S ((z i).addEdges {e})) (fun _ => 1/6) := by
  classical
  have he : ∑ i, p i = ∑ _ : Unit, (1:ℝ) := by simp [hs]
  have hr : Routed p (fun _ : Unit => 1) (fun i _ => Interior g S (z i))
      (fun i (_ : Unit) e => (e ∈ inside g S ∧ Interior g S ((z i).addEdges {e})) ∧ True)
      (fun _ => 1/6) := by
    apply (route_iff_rectangles
      (A := fun i e => e ∈ inside g S ∧ Interior g S ((z i).addEdges {e}))
      (B := fun _ _ => True) he).mpr
    intro D F Z hfree hpaid
    by_cases hF : () ∈ F
    · have hall : F = univ := eq_univ_of_forall fun j => by cases j; exact hF
      have hle := sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun i _ _ => hp i)
      rw [hall,← he]
      exact hle.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => by norm_num))
    have hbound : (D.image a).card ≤ Z.card := by
      apply ht.demand h3 (image_subset_iff.mpr fun i _ => ha i)
      intro e h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨X,hX,hfix⟩ := (hl i).exits hu (hd i) ht (ha i) (hc i) (hfree i hi () hF)
      exact ⟨X,hX,fun e he' => hpaid i hi () hF e ⟨(mem_inter.mp he').1,hfix e he'⟩ trivial⟩
    have hmap (i) (hi : i ∈ D) : a i ∈ D.image a := mem_image_of_mem _ hi
    rw [← sum_fiberwise_of_maps_to hmap]
    refine (sum_le_sum (g := fun _ => 1/6) fun e he => ?_).trans ?_
    · obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ D))
        (fun i _ _ => hp i)).trans (hm _ (ha i))
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by norm_num)
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbound) (by norm_num)
  exact hr.change fun _ _ _ h => Or.inr h.1

#print axioms Triples.route

/-- Refine the input probability space without a change to its law.
A new repair connects both colors in the shore. Each edge has load at most one sixth. -/
theorem Triples.law (h3 : ThreeInside g S) (ht : Triples g S T U)
    (hu : u ∉ S) (a : I → E) (z : I → Row E) (b : I → Bool)
    (ha : ∀ i, a i ∈ T ∪ U)
    (hd : ∀ i, CleanSix g u S (z i)) (hl : ∀ i, Local g u S (z i))
    (hc : ∀ i, color (z i).x (b i) ∩ border g S = major T U (a i))
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ e ∈ T ∪ U, (∑ i ∈ univ.filter (fun i => a i = e), p i) ≤ 1/6) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℝ) (r : Ω → I) (H : Ω → Finset E),
      (∀ w, 0 ≤ q w) ∧ (∑ w, q w = 1) ∧
      (∀ c : I → ℝ, (∑ w, q w * c (r w)) = ∑ i, p i * c i) ∧
      (∀ w, (H w).card ≤ 1 ∧ H w ⊆ inside g S ∧ Interior g S ((z (r w)).addEdges (H w))) ∧
      ∀ e, (∑ w, if e ∈ H w then q w else 0) ≤ 1/6 := by
  classical
  obtain ⟨q,⟨hq,hmean⟩,hcap⟩ := ht.route h3 hu a z b ha hd hl hc hp hs hm
  refine ⟨_,inferInstance,q,fun w => w.val.1.1,fun w => w.val.1.2.toFinset,hq,?_,?_,?_,?_⟩
  · simpa [mean,hs] using hmean (fun _ => 1) (fun _ => 0)
  · intro c
    simpa [mean] using hmean c (fun _ => 0)
  · rintro ⟨⟨⟨i,_|e⟩,_⟩,h⟩
    · change Interior g S (z i) at h
      simpa [Row.addEdges] using h
    change _ ∧ _ at h
    simpa using h
  intro e
  simpa [mul_ite] using hcap e

#print axioms Triples.law

end
end RailBridge.ShorePrice
