import SubdivideSA
import FullOrder
import SquareForms

/-!
Edge subdivision preserves the ordered subtour sum-of-squares system.
-/

namespace SubdivideSOS

open Finset Localizing LiftedSubtour SubtourSquares DetourTransfer

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

local instance allowedDecidable (a b : V) (S : Finset (Option V × Option V)) :
    Decidable (SubdivideSA.allowed a b S) := Classical.propDecidable _

omit [Fintype V] in
private theorem psd_moment (a b : V) {k : ℕ} {m : Finset (V × V) → ℝ}
    (hm : PSD k m) : PSD k (SubdivideSA.moment a b m) := by
  classical
  intro T _ S y hS
  let A : T → Finset (V × V) := fun i => SubdivideSA.oldSet a b (S i)
  let z : T → ℝ := fun i => if SubdivideSA.allowed a b (S i) then y i else 0
  have hA : ∀ i, (A i).card ≤ k := fun i =>
    (SubdivideSA.oldSet_card_le a b (S i)).trans (hS i)
  have hpos := hm T A z hA
  have heq :
      (∑ i : T, ∑ j : T, y i * y j * SubdivideSA.moment a b m (S i ∪ S j)) =
        ∑ i : T, ∑ j : T, z i * z j * m (A i ∪ A j) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases hiA : SubdivideSA.allowed a b (S i) <;>
      by_cases hjA : SubdivideSA.allowed a b (S j)
    · simp [SubdivideSA.moment,SubdivideSA.allowed_union,SubdivideSA.oldSet_union,
        A,z,hiA,hjA]
    · have hU : ¬ SubdivideSA.allowed a b (S i ∪ S j) := by
        simp [SubdivideSA.allowed_union,hiA,hjA]
      simp [SubdivideSA.moment,A,z,hiA,hjA,hU]
    · have hU : ¬ SubdivideSA.allowed a b (S i ∪ S j) := by
        simp [SubdivideSA.allowed_union,hiA,hjA]
      simp [SubdivideSA.moment,A,z,hiA,hjA,hU]
    · have hU : ¬ SubdivideSA.allowed a b (S i ∪ S j) := by
        simp [SubdivideSA.allowed_union,hiA,hjA]
      simp [SubdivideSA.moment,A,z,hiA,hjA,hU]
  rw [heq]
  exact hpos

private theorem square_feasible {d : ℕ} {m : Finset (V × V) → ℝ}
    (hm : SubtourSOS d m) {T : Type} [Fintype T]
    (S : T → Finset (V × V)) (y : T → ℝ) (hS : ∀ i, (S i).card ≤ d) :
    feasible (quadratic m S y)
      (fun u v => quadratic (fun U => m (insert (u,v) U)) S y) := by
  let q := quadratic m S y
  let x : V → V → ℝ := fun u v => quadratic (fun U => m (insert (u,v) U)) S y
  have hUnion (i j : T) : (S i ∪ S j).card ≤ 2 * d := by
    exact (card_union_le _ _).trans (by have hi := hS i; have hj := hS j; omega)
  refine {
    nonneg_q := ?_
    nonneg_x := ?_
    le_q := ?_
    symm := ?_
    diag := ?_
    row_sum := ?_
    subtour := ?_ }
  · exact hm.psd T S y (fun i => Nat.le_succ_of_le (hS i))
  · intro u v
    exact (psd_insert hm.psd (u,v)) T S y hS
  · intro u v
    have hnonneg := (psd_sub_insert hm.psd (u,v)) T S y hS
    change 0 ≤ quadratic (fun U => m U - m (insert (u,v) U)) S y at hnonneg
    rw [quadratic_sub] at hnonneg
    exact sub_nonneg.mp hnonneg
  · intro u v
    dsimp only [x,quadratic]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hm.symm _ (hUnion i j) u v]
  · intro u
    dsimp only [x,quadratic]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    rw [hm.diag _ (hUnion i j) u,mul_zero]
  · intro u
    change (∑ v : V, quadratic (fun U => m (insert (u,v) U)) S y) =
      2 * quadratic m S y
    unfold quadratic
    calc
      (∑ v : V, ∑ i : T, ∑ j : T,
          y i * y j * m (insert (u,v) (S i ∪ S j))) =
          ∑ i : T, ∑ v : V, ∑ j : T,
            y i * y j * m (insert (u,v) (S i ∪ S j)) := sum_comm
      _ = ∑ i : T, ∑ j : T, ∑ v : V,
            y i * y j * m (insert (u,v) (S i ∪ S j)) := by
          apply sum_congr rfl
          intro i hi
          rw [sum_comm]
      _ = 2 * ∑ i : T, ∑ j : T, y i * y j * m (S i ∪ S j) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro j hj
          rw [← mul_sum,hm.row_sum _ (hUnion i j) u]
          ring
  · intro f hf
    have hloc := hm.subtour_psd f hf T S y hS
    change 0 ≤ quadratic (subtourResidual m f) S y at hloc
    rw [quadratic_subtour] at hloc
    linarith

omit [Fintype V] in
private theorem quadratic_moment (a b : V) {m : Finset (V × V) → ℝ}
    {T : Type} [Fintype T] (S : T → Finset (Option V × Option V)) (y : T → ℝ) :
    quadratic (SubdivideSA.moment a b m) S y =
      quadratic m (fun i => SubdivideSA.oldSet a b (S i))
        (fun i => if SubdivideSA.allowed a b (S i) then y i else 0) := by
  classical
  unfold quadratic
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hiA : SubdivideSA.allowed a b (S i) <;>
    by_cases hjA : SubdivideSA.allowed a b (S j)
  · simp [SubdivideSA.moment,SubdivideSA.allowed_union,SubdivideSA.oldSet_union,
      hiA,hjA]
  · have hU : ¬ SubdivideSA.allowed a b (S i ∪ S j) := by
      simp [SubdivideSA.allowed_union,hiA,hjA]
    simp [SubdivideSA.moment,hiA,hjA,hU]
  · have hU : ¬ SubdivideSA.allowed a b (S i ∪ S j) := by
      simp [SubdivideSA.allowed_union,hiA,hjA]
    simp [SubdivideSA.moment,hiA,hjA,hU]
  · have hU : ¬ SubdivideSA.allowed a b (S i ∪ S j) := by
      simp [SubdivideSA.allowed_union,hiA,hjA]
    simp [SubdivideSA.moment,hiA,hjA,hU]

omit [Fintype V] in
private theorem scaledMatrix_eq_image (q : ℝ) (a b : V) (x : V → V → ℝ)
    (u v : Option V) :
    SubdivideSA.scaledMatrix q a b x u v =
      match SubdivideSA.arcImage a b (u,v) with
      | .fixed => q
      | .zero => 0
      | .old p => x p.1 p.2 := by
  cases u with
  | none =>
      cases v with
      | none => rfl
      | some v => by_cases hv : v = a ∨ v = b <;> simp [SubdivideSA.scaledMatrix,
          SubdivideSA.arcImage,hv]
  | some u =>
      cases v with
      | none => by_cases hu : u = a ∨ u = b <;> simp [SubdivideSA.scaledMatrix,
          SubdivideSA.arcImage,hu]
      | some v =>
          by_cases huv : (u = a ∧ v = b) ∨ (u = b ∧ v = a) <;>
            simp [SubdivideSA.scaledMatrix,SubdivideSA.arcImage,huv]

omit [Fintype V] in
private theorem quadratic_edge (a b : V) {m : Finset (V × V) → ℝ}
    {T : Type} [Fintype T] (S : T → Finset (Option V × Option V)) (y : T → ℝ)
    (u v : Option V) :
    let A := fun i => SubdivideSA.oldSet a b (S i)
    let z := fun i => if SubdivideSA.allowed a b (S i) then y i else 0
    let q := quadratic m A z
    let x := fun p r => quadratic (fun U => m (insert (p,r) U)) A z
    quadratic (fun U => SubdivideSA.moment a b m (insert (u,v) U)) S y =
      SubdivideSA.scaledMatrix q a b x u v := by
  classical
  dsimp only
  rw [scaledMatrix_eq_image]
  cases he : SubdivideSA.arcImage a b (u,v) with
  | fixed =>
      rw [← quadratic_moment a b S y]
      unfold quadratic
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      change y i * y j * SubdivideSA.moment a b m (insert (u,v) (S i ∪ S j)) =
        y i * y j * SubdivideSA.moment a b m (S i ∪ S j)
      rw [SubdivideSA.moment_insert_fixed a b m he]
  | zero =>
      unfold quadratic
      apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro j hj
      change y i * y j * SubdivideSA.moment a b m (insert (u,v) (S i ∪ S j)) = 0
      rw [SubdivideSA.moment_insert_zero a b m he,mul_zero]
  | old p =>
      unfold quadratic
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      change y i * y j * SubdivideSA.moment a b m (insert (u,v) (S i ∪ S j)) =
        (if SubdivideSA.allowed a b (S i) then y i else 0) *
          (if SubdivideSA.allowed a b (S j) then y j else 0) *
            m (insert p (SubdivideSA.oldSet a b (S i) ∪ SubdivideSA.oldSet a b (S j)))
      rw [SubdivideSA.moment_insert_old a b m he]
      by_cases hiA : SubdivideSA.allowed a b (S i) <;>
        by_cases hjA : SubdivideSA.allowed a b (S j)
      · simp [SubdivideSA.allowed_union,SubdivideSA.oldSet_union,hiA,hjA]
      · have hU : ¬ SubdivideSA.allowed a b (S i ∪ S j) := by
          simp [SubdivideSA.allowed_union,hiA,hjA]
        simp [hiA,hjA,hU]
      · have hU : ¬ SubdivideSA.allowed a b (S i ∪ S j) := by
          simp [SubdivideSA.allowed_union,hiA,hjA]
        simp [hiA,hjA,hU]
      · have hU : ¬ SubdivideSA.allowed a b (S i ∪ S j) := by
          simp [SubdivideSA.allowed_union,hiA,hjA]
        simp [hiA,hjA,hU]

/-- An ordered edge is fixed through the equality degree of order `d`. -/
def Fixed (d : ℕ) (m : Finset (V × V) → ℝ) (e : V × V) : Prop :=
  ∀ S, S.card ≤ 2 * d → m (insert e S) = m S

omit [Fintype V] in
private theorem fixed_new_of_fixed_image {d : ℕ} {m : Finset (V × V) → ℝ}
    {a b : V} {e : Option V × Option V}
    (he : SubdivideSA.arcImage a b e = .fixed) :
    Fixed d (SubdivideSA.moment a b m) e := by
  intro S hS
  exact SubdivideSA.moment_insert_fixed a b m he S

omit [Fintype V] in
private theorem fixed_new_of_old_image {d : ℕ} {m : Finset (V × V) → ℝ}
    {a b : V} {e : Option V × Option V} {p : V × V}
    (he : SubdivideSA.arcImage a b e = .old p) (hp : Fixed d m p) :
    Fixed d (SubdivideSA.moment a b m) e := by
  intro S hS
  rw [SubdivideSA.moment_insert_old a b m he]
  by_cases hA : SubdivideSA.allowed a b S
  · rw [if_pos hA,SubdivideSA.moment,if_pos hA]
    exact hp _ ((SubdivideSA.oldSet_card_le a b S).trans hS)
  · rw [if_neg hA,SubdivideSA.moment,if_neg hA]

/-- At a unit singleton the moment matrix forces each product with this edge. -/
theorem fixed_of_one {d : ℕ} {m : Finset (V × V) → ℝ} (hm : SubtourSOS d m)
    {e : V × V} (he : m {e} = 1) : Fixed d m e := by
  intro S hS
  exact FullOrder.fixed_full (by omega) hm.psd (he.trans hm.norm.symm) S (by omega)

theorem subtourSOS_moment {d : ℕ}
    {m : Finset (V × V) → ℝ} (hm : SubtourSOS d m)
    {a b : V} (hab : a ≠ b) (hfix : Fixed d m (a,b)) :
    SubtourSOS d (SubdivideSA.moment a b m) := by
  let M := SubdivideSA.moment a b m
  refine {
    norm := by simp [M,SubdivideSA.moment,SubdivideSA.allowed,
      SubdivideSA.oldSet,hm.norm]
    psd := psd_moment a b hm.psd
    subtour_psd := ?_
    symm := ?_
    diag := ?_
    row_sum := ?_ }
  · intro f hf T instT S y hS
    letI : Fintype T := instT
    let A : T → Finset (V × V) := fun i => SubdivideSA.oldSet a b (S i)
    let z : T → ℝ := fun i => if SubdivideSA.allowed a b (S i) then y i else 0
    let q := quadratic m A z
    let x : V → V → ℝ := fun u v => quadratic (fun U => m (insert (u,v) U)) A z
    have hA : ∀ i, (A i).card ≤ d := fun i =>
      (SubdivideSA.oldSet_card_le a b (S i)).trans (hS i)
    have hx := square_feasible hm A z hA
    have hxab : x a b = q := by
      unfold x q quadratic
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have hcard : (A i ∪ A j).card ≤ 2 * d := by
        calc
          (A i ∪ A j).card ≤ (A i).card + (A j).card := card_union_le _ _
          _ ≤ d + d := Nat.add_le_add (hA i) (hA j)
          _ = 2 * d := by omega
      change z i * z j * m (insert (a,b) (A i ∪ A j)) =
        z i * z j * m (A i ∪ A j)
      rw [hfix _ hcard]
    have hnew := SubdivideSA.scaledMatrix_feasible hab hx hxab
    have hcut := hnew.subtour f hf
    change 0 ≤ quadratic (subtourResidual M f) S y
    rw [quadratic_subtour]
    rw [show quadratic M S y = q by
      exact quadratic_moment a b S y]
    have hedge : ∀ u v,
        quadratic (fun U => M (insert (u,v) U)) S y =
          SubdivideSA.scaledMatrix q a b x u v := by
      intro u v
      exact quadratic_edge a b S y u v
    simp_rw [hedge]
    linarith
  · intro U hU u v
    by_cases hAllowed : SubdivideSA.allowed a b U
    · let A := SubdivideSA.oldSet a b U
      let q := m A
      let x : V → V → ℝ := fun i j => m (insert (i,j) A)
      have hA : A.card ≤ 2 * d := (SubdivideSA.oldSet_card_le a b U).trans hU
      have hedge : ∀ i j,
          M (insert (i,j) U) = SubdivideSA.scaledMatrix q a b x i j := by
        intro i j
        have h := quadratic_edge (m := m) a b (S := fun _ : Unit => U) (fun _ => 1) i j
        simpa [quadratic,hAllowed,A,q,x] using h
      change M (insert (u,v) U) = M (insert (v,u) U)
      rw [hedge u v,hedge v u]
      cases u with
      | none => cases v <;> rfl
      | some u =>
          cases v with
          | none => rfl
          | some v =>
              by_cases hc : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
              · rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
                  simp [SubdivideSA.scaledMatrix]
              · have hc' : ¬((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by
                  simpa [and_comm,or_comm] using hc
                simp only [SubdivideSA.scaledMatrix,hc,hc',if_false]
                exact hm.symm A hA u v
    · have hz (e : Option V × Option V) : M (insert e U) = 0 := by
        unfold M SubdivideSA.moment
        rw [if_neg]
        intro h
        apply hAllowed
        intro p hp
        exact h p (mem_insert_of_mem hp)
      change M (insert (u,v) U) = M (insert (v,u) U)
      rw [hz, hz]
  · intro U hU u
    by_cases hAllowed : SubdivideSA.allowed a b U
    · let A := SubdivideSA.oldSet a b U
      let q := m A
      let x : V → V → ℝ := fun i j => m (insert (i,j) A)
      have hA : A.card ≤ 2 * d := (SubdivideSA.oldSet_card_le a b U).trans hU
      have hedge : M (insert (u,u) U) = SubdivideSA.scaledMatrix q a b x u u := by
        have h := quadratic_edge (m := m) a b (S := fun _ : Unit => U) (fun _ => 1) u u
        simpa [quadratic,hAllowed,A,q,x] using h
      change M (insert (u,u) U) = 0
      rw [hedge]
      cases u with
      | none => rfl
      | some u =>
          simp only [SubdivideSA.scaledMatrix]
          split
          · rename_i h
            rcases h with ⟨hua,hub⟩ | ⟨hub,hua⟩
            · exact (hab (hua.symm.trans hub)).elim
            · exact (hab (hua.symm.trans hub)).elim
          · exact hm.diag A hA u
    · change M (insert (u,u) U) = 0
      unfold M SubdivideSA.moment
      rw [if_neg]
      intro h
      apply hAllowed
      intro p hp
      exact h p (mem_insert_of_mem hp)
  · intro U hU u
    by_cases hAllowed : SubdivideSA.allowed a b U
    · let A := SubdivideSA.oldSet a b U
      let q := m A
      let x : V → V → ℝ := fun i j => m (insert (i,j) A)
      have hA : A.card ≤ 2 * d := (SubdivideSA.oldSet_card_le a b U).trans hU
      have hedge : ∀ v,
          M (insert (u,v) U) = SubdivideSA.scaledMatrix q a b x u v := by
        intro v
        have h := quadratic_edge (m := m) a b (S := fun _ : Unit => U) (fun _ => 1) u v
        simpa [quadratic,hAllowed,A,q,x] using h
      change (∑ v, M (insert (u,v) U)) = 2 * M U
      simp_rw [hedge]
      rw [SubdivideSA.scaledMatrix_row_sum hab (hm.row_sum A hA)
        (hm.symm A hA) (hfix A hA)]
      unfold M SubdivideSA.moment
      rw [if_pos hAllowed]
    · have hz (v : Option V) : M (insert (u,v) U) = 0 := by
        unfold M SubdivideSA.moment
        rw [if_neg]
        intro h
        apply hAllowed
        intro p hp
        exact h p (mem_insert_of_mem hp)
      change (∑ v, M (insert (u,v) U)) = 2 * M U
      simp_rw [hz]
      unfold M SubdivideSA.moment
      rw [if_neg hAllowed]
      simp

/-- Subdivision preserves the ordered subtour sum-of-squares system. -/
theorem exists_subdivision {d : ℕ} (_hd : 1 ≤ d)
    {m : Finset (V × V) → ℝ} (hm : SubtourSOS d m)
    {a b : V} (hab : a ≠ b) (hfix : Fixed d m (a,b))
    (_hfix' : Fixed d m (b,a)) :
    ∃ M : Finset (Option V × Option V) → ℝ,
      SubtourSOS d M ∧
      (fun u v => M {(u,v)}) =
        SubdivideSA.matrix a b (fun u v => m {(u,v)}) ∧
      Fixed d M (some a,none) ∧ Fixed d M (none,some a) ∧
      Fixed d M (some b,none) ∧ Fixed d M (none,some b) ∧
      (∀ e p, SubdivideSA.arcImage a b e = .old p →
        Fixed d m p → Fixed d M e) ∧
      M = SubdivideSA.moment a b m := by
  let M := SubdivideSA.moment a b m
  refine ⟨M,subtourSOS_moment hm hab hfix,?_,?_,?_,?_,?_,?_,rfl⟩
  · funext u v
    exact SubdivideSA.moment_singleton hm.norm u v
  · apply fixed_new_of_fixed_image
    simp [SubdivideSA.arcImage]
  · apply fixed_new_of_fixed_image
    simp [SubdivideSA.arcImage]
  · apply fixed_new_of_fixed_image
    simp [SubdivideSA.arcImage]
  · apply fixed_new_of_fixed_image
    simp [SubdivideSA.arcImage]
  · intro e p he hp
    exact fixed_new_of_old_image he hp

#print axioms exists_subdivision

end

end SubdivideSOS
