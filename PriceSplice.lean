import StarPrices

/-!
# Four prices across a cut

Each interior edge has a price only on the first side.
The second side pays for all cut edges.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {S : Finset V}

private theorem connected_repair (r : S) (x y : E → Bool) (b : Bool) (A B : Finset E)
    (hi : Connected (interior (sideGraph g S) r) (color x b ∪ A))
    (ho : Connected (sideGraph g Sᶜ) (color y b ∪ B)) :
    Connected g (color (paint g S (fun _ : Unit => x) (fun _ => y) ()) b ∪
      univ.filter fun e => if (g e).1 ∈ S ∧ (g e).2 ∈ S then e ∈ A else e ∈ B) := by
  intro f hf u v
  have hh : ∀ i j : S, f i.val = f j.val := by
    apply hi (fun i => f i.val)
    intro e he
    by_cases ha : (g e).1 ∈ S <;> by_cases hb : (g e).2 ∈ S <;>
      simp only [interior,sideGraph,sideVertex,ha,hb,↓reduceDIte]
    exact hf e (by simpa [paint,color,ha,hb] using he)
  let F : Option ↥(Sᶜ) → Bool := Option.elim' (f r.val) (fun i => f i.val)
  have eq (i : V) : F (sideVertex Sᶜ i) = f i := by
    by_cases h : i ∈ S
    · rw [side_none _ (by simpa using h)]
      exact hh r ⟨i,h⟩
    · simp [sideVertex,h,F]
  rw [← eq u,← eq v]
  refine ho F ?_ _ _
  intro e he
  simp only [sideGraph,eq]
  by_cases h : (g e).1 ∈ S ∧ (g e).2 ∈ S
  · exact hh ⟨_,h.1⟩ ⟨_,h.2⟩
  · exact hf e (by simpa [paint,color,h] using he)

omit [Fintype E] in
private theorem sum_shores (S : Finset V) (f : V → ℝ) :
    ∑ v, f v = (∑ v : S, f v.val) + ∑ v : ↥(Sᶜ), f v.val := by
  rw [← sum_add_sum_compl S f]
  rw [sum_coe_sort S f,sum_coe_sort Sᶜ f]


/-- The four prices at a contracted vertex pay for the interior of a shore. -/
theorem ClosedPrices.splice (r : S)
    (hi : OpenPrices (sideGraph g S))
    (ho : ClosedPrices (sideGraph g Sᶜ)) : ClosedPrices g := by
  intro w hw C hC
  let inn (e : E) := (g e).1 ∈ S ∧ (g e).2 ∈ S
  let wi (e) := if inn e then w e else 0
  let wo (e) := if inn e then 0 else w e
  obtain ⟨P,hP,hr⟩ := hi wi (by intro e; dsimp [wi]; split <;> simp [hw])
    (fun v => C v.val) (fun v => by rw [side_star]; exact hC _)
  let D : Option ↥(Sᶜ) → (E → Bool) → ℝ := Option.elim' P (fun v => C v.val)
  obtain ⟨y,B,hy,hB,hcost⟩ := ho wo (by intro e; dsimp [wo]; split <;> simp [hw]) D (by
    rintro (_|v)
    · rw [other_root]; exact hP
    · rw [side_star]; exact hC _)
  obtain ⟨x,A,hx,he,hA,hprice⟩ := hr y (by rw [← other_root]; exact hy none)
  let z := paint g S (fun _ : Unit => x) (fun _ => y) ()
  let H := univ.filter fun e => if inn e then e ∈ A else e ∈ B
  have hz (v : S) : ∀ d ∈ star g v.val, z d = x d :=
    paint_left (X := fun _ : Unit => x) (Y := fun _ => y) (fun _ => he) () v
  have hl (v : ↥(Sᶜ)) : ∀ d ∈ star g v.val, z d = y d :=
    paint_right (X := fun _ : Unit => x) (Y := fun _ => y) () v
  refine ⟨z,H,?_,fun b => connected_repair r x y b A B (hA r b) (hB b),?_⟩
  · intro v
    by_cases hv : v ∈ S
    · let i : S := ⟨v,hv⟩
      have h := hx (some i)
      rw [side_star] at h
      rwa [sum_congr rfl (fun d hd => congrArg Bool.toNat (hz i d hd))]
    · let i : ↥(Sᶜ) := ⟨v,mem_compl.mpr hv⟩
      have h := hy (some i)
      rw [side_star] at h
      rwa [sum_congr rfl (fun d hd => congrArg Bool.toNat (hl i d hd))]
  · have hfee : ∑ e ∈ H, w e = (∑ e ∈ A, wi e) + ∑ e ∈ B, wo e := by
      unfold H
      have hu (T : Finset E) (k : E → ℝ) :
          ∑ e ∈ T, k e = ∑ e, if e ∈ T then k e else 0 := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      rw [sum_filter,hu A,hu B,← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      by_cases h : inn e <;> simp [wi,wo,h]
    have hw' : ∑ e, w e = (∑ e, wi e) + ∑ e, wo e := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun e _ => by by_cases h : inn e <;> simp [wi,wo,h]
    have hc : ∑ v, C v z = (∑ i : S, C i.val x) + ∑ i : ↥(Sᶜ), C i.val y := by
      rw [sum_shores S]
      exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => (hC _).congr (hz i))
        (sum_congr rfl fun i _ => (hC _).congr (hl i))
    rw [Fintype.sum_option] at hcost
    simp only [D,Option.elim'] at hcost
    rw [hfee,hw',hc]
    linarith only [hprice,hcost]

#print axioms ClosedPrices.splice
end
end RailBridge.Paired
