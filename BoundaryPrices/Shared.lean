import BoundaryPrices.Allowances

/-!
# One budget for initial repairs and the last connection

The boundary colors are fixed. Each shore supplies a law of visible
rows. The two laws have the same total mass. A new edge is necessary
only if two splits conflict.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

variable [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} {cap : E → ℝ} {B : E → ℝ}

omit [Fintype V] in
/-- The marginal laws fix the initial load of each edge. -/
private theorem initial_load {Ω : Type} [Fintype Ω] {z : Ω → ℝ} {x : Ω → X} {y : Ω → Y}
    (hm : ∀ a c, (∑ w, z w * (a (x w) + c (y w))) = mean p q a c) (e : E) :
    (∑ w, if e ∈ (glue g S (f (x w)) (h (y w))).H then z w else 0) =
      if e ∈ inside g S then ∑ i, if e ∈ (f i).H then p i else 0
      else ∑ j, if e ∈ (h j).H then q j else 0 := by
  by_cases he : e ∈ inside g S
  · simpa [mean,glue,he,mul_ite] using hm (fun i => if e ∈ (f i).H then 1 else 0) (fun _ => 0)
  simpa [mean,glue,he,mul_ite] using hm (fun _ => 0) (fun j => if e ∈ (h j).H then 1 else 0)

omit [Fintype V] in
/-- Add the assigned edge to the initial repair and keep both marginal laws. -/
theorem total_law {P : Finset E}
    (hroute : Routed p q (fun i j => Valid g u (glue g S (f i) (h j)))
      (fun i j e => e ∈ P ∧ Valid g u ((glue g S (f i) (h j)).addEdges {e})) cap)
    (hinit : ∀ e,
      (if e ∈ inside g S then ∑ i, if e ∈ (f i).H then p i else 0
       else ∑ j, if e ∈ (h j).H then q j else 0) + cap e ≤ B e) :
    ∃ (Ω : Type) (_ : Fintype Ω) (z : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (H : Ω → Finset E),
      (∀ w, 0 ≤ z w) ∧ (∑ w, z w = ∑ i, p i) ∧
      (∀ a c, (∑ w, z w * (a (x w) + c (y w))) = mean p q a c) ∧
      (∀ w, (H w).card ≤ 1 ∧ H w ⊆ P ∧
        Valid g u ((glue g S (f (x w)) (h (y w))).addEdges (H w))) ∧
      ∀ e, (∑ w, if e ∈ (glue g S (f (x w)) (h (y w))).H ∪ H w then z w else 0) ≤ B e := by
  obtain ⟨z,⟨hz,hmean⟩,hcap⟩ := hroute
  refine ⟨_,inferInstance,z,fun w => w.val.1.1,fun w => w.val.2,fun w => w.val.1.2.toFinset,
    hz,?_,hmean,?_,?_⟩
  · simpa [mean] using hmean (fun _ => 1) (fun _ => 0)
  · rintro ⟨⟨⟨i,_|e⟩,j⟩,h⟩
    · change Valid _ _ _ at h
      simpa [Row.addEdges] using h
    change e ∈ P ∧ Valid _ _ _ at h
    simpa using h
  intro e
  have hi := initial_load (g := g) (S := S) (f := f) (h := h)
    (x := fun w => w.val.1.1) (y := fun w => w.val.2) (z := z) hmean e
  refine le_trans ?_ (hinit e)
  rw [← hi]
  refine le_trans ?_ (add_le_add_left (hcap e) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  simp only [mem_union,Option.mem_toFinset,Option.mem_def]
  split_ifs <;> first | linarith only [hz w] | tauto

#print axioms total_law

/-- The total repair probability includes the initial edges of the two rows. -/
theorem shared_law (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hc : ∀ e, 0 ≤ cap e)
    (hinit : ∀ e,
      (if e ∈ inside g S then ∑ i, if e ∈ (f i).H then p i else 0
       else ∑ j, if e ∈ (h j).H then q j else 0) + cap e ≤ B e)
    {r : ↥((A.erase o).powersetCard 2) → ℝ}
    (hcut : ∀ B ⊆ S, ∀ k : ↥((A.erase o).powersetCard 2), A ∩ border g B = k.val →
      r k ≤ ∑ e ∈ across g S B, cap e)
    (hs : ∀ k, (∑ i ∈ univ.filter (fun i => splitAt g u S b A o f i k), p i) +
      (∑ j ∈ univ.filter (fun j => splitAt g u Sᶜ b A o h j k), q j) ≤
        (∑ j, q j) + r k)
    (hm : (∑ i ∈ univ.filter (fun i => splitTest (splitAt g u S b A o f) none i), p i) +
      (∑ j ∈ univ.filter (fun j => banTest (splitAt g u Sᶜ b A o h) none j), q j) ≤
        (∑ j, q j) + (∑ k, r k)/2) :
    ∃ (Ω : Type) (_ : Fintype Ω) (z : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (H : Ω → Finset E),
      (∀ w, 0 ≤ z w) ∧ (∑ w, z w = ∑ i, p i) ∧
      (∀ a c, (∑ w, z w * (a (x w) + c (y w))) = mean p q a c) ∧
      (∀ w, (H w).card ≤ 1 ∧ H w ⊆ inside g S ∧
        Valid g u ((glue g S (f (x w)) (h (y w))).addEdges (H w))) ∧
      ∀ e, (∑ w, if e ∈ (glue g S (f (x w)) (h (y w))).H ∪ H w then z w else 0) ≤ B e :=
  total_law (residual_cuts hu hd ha h4 ho hl hr hp hq he hc hcut hs hm) hinit

#print axioms shared_law

/-- For one of the six minority pairs, a bound on each initial
edge load and four mass inequalities suffice for the total budget. -/
theorem Triples.shared {T U : Finset E} (ht : Triples g S T U)
    (h3 : ThreeInside g S) {a : E} (hi : a ∈ T ∪ U)
    (hA : A = major T U a)
    (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hp' : ∑ i, p i = 1) (hq' : ∑ j, q j = 1)
    {θ : ℝ} (htheta : θ ≤ 1/6)
    (hle : ∀ e ∈ inside g S, (∑ i, if e ∈ (f i).H then p i else 0) ≤ θ)
    (hre : ∀ e ∉ inside g S, (∑ j, if e ∈ (h j).H then q j else 0) ≤ 1/6)
    (hs : ∀ k, (∑ i ∈ univ.filter (fun i => splitAt g u S b A o f i k), p i) +
      (∑ j ∈ univ.filter (fun j => splitAt g u Sᶜ b A o h j k), q j) ≤
        5/3 - 4*θ)
    (hm : (∑ i ∈ univ.filter (fun i => splitTest (splitAt g u S b A o f) none i), p i) +
      (∑ j ∈ univ.filter (fun j => banTest (splitAt g u Sᶜ b A o h) none j), q j) ≤
        2 - 6*θ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (z : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (H : Ω → Finset E),
      (∀ w, 0 ≤ z w) ∧ (∑ w, z w = 1) ∧
      (∀ a c, (∑ w, z w * (a (x w) + c (y w))) = mean p q a c) ∧
      (∀ w, (H w).card ≤ 1 ∧ H w ⊆ inside g S ∧
        Valid g u ((glue g S (f (x w)) (h (y w))).addEdges (H w))) ∧
      ∀ e, (∑ w, if e ∈ (glue g S (f (x w)) (h (y w))).H ∪ H w then z w else 0) ≤ 1/6 := by
  have h4 : A.card = 4 := hA ▸ major_card ht.left ht.right ht.disjoint a
  let cap (e : E) : ℝ := if e ∈ inside g S then 1/6 - θ else 0
  have hc (e) : 0 ≤ cap e := by
    unfold cap
    split
    · exact sub_nonneg.mpr htheta
    exact le_rfl
  have hc' : 0 ≤ 1/6 - θ := sub_nonneg.mpr htheta
  have hcut (B : Finset V) (hB : B ⊆ S) (k : ↥((A.erase o).powersetCard 2)) (hk : A ∩ border g B = k.val) :
      4 * (1/6 - θ) ≤ ∑ e ∈ across g S B, cap e := by
    have hsize : 4 ≤ (across g S B).card := by
      apply ht.four h3 hi
      refine ⟨hB,?_⟩
      rw [← hA,hk]
      exact (mem_powersetCard.mp k.property).2
    calc
      _ ≤ ((across g S B).card : ℝ) * (1/6 - θ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hc'
      _ = ∑ _e ∈ across g S B, (1/6 - θ) := by rw [sum_const,nsmul_eq_mul]
      _ = _ := sum_congr rfl fun e he => (if_pos (mem_inter.mp he).1).symm
  have he := hp'.trans hq'.symm
  nth_rw 1 [← hp']
  refine shared_law (B := fun _ => 1/6) (r := fun _ => 4 * (1/6 - θ))
    hu hd ha h4 ho hl hr hp hq he hc ?_ hcut ?_ ?_
  · intro e
    by_cases hmem : e ∈ inside g S
    · simp only [cap,if_pos hmem]
      linarith only [hle e hmem]
    simpa only [cap,if_neg hmem,add_zero] using hre e hmem
  · intro k
    rw [hq']
    exact (hs k).trans_eq (by ring)
  rw [hq',sum_const,card_univ,three_splits h4 ho,nsmul_eq_mul]
  exact hm.trans_eq (by push_cast; ring)

#print axioms Triples.shared

end
end RailBridge.ShorePrice
