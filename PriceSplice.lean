import StarPrices

/-!
# Four prices across a cut with a specified root

Each interior edge has a price only on the first side.
The second side pays for all cut edges.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {S : Finset V}

/-- The graph on all vertices other than u is connected. -/
def Away (g : E → V × V) (u : V) (Y : Finset E) : Prop :=
  ∀ f : V → Bool, (∀ e ∈ Y, (g e).1 ≠ u → (g e).2 ≠ u → f (g e).1 = f (g e).2) →
    ∀ i j, i ≠ u → j ≠ u → f i = f j

/-- One price at the root pays for each even choice of colors there. -/
def PriceReply (g : E → V × V) (u : V) (w : E → ℝ) (C : V → (E → Bool) → ℝ) : Prop :=
  ∃ P, StarPrice (star g u) P ∧ ∀ y : E → Bool,
    Even (∑ e ∈ star g u, (y e).toNat) →
    ∃ x H, Parity g x ∧ (∀ d ∈ star g u, x d = y d) ∧
      (∀ b, Away g u (color x b ∪ H)) ∧
      6 * (∑ d ∈ H, w d) + ∑ v, C v x ≤ (∑ d, w d) + P y

/-- Keep the specified root after contraction of a smaller shore. -/
def RootedPrices (g : E → V × V) (u : V) : Prop :=
  ∀ w : E → ℝ, (∀ d, 0 ≤ w d) →
    ∀ C : V → (E → Bool) → ℝ, (∀ v, StarPrice (star g v) (C v)) →
      C u = (fun _ => 0) → PriceReply g u w C

private theorem side_root (u : ↥(Sᶜ)) (i : V) :
    sideVertex Sᶜ i = some u ↔ i = u.val := by
  constructor
  · intro hi
    by_cases hv : i ∈ Sᶜ
    · simpa [sideVertex,hv,Subtype.ext_iff] using hi
    · simp [side_none _ hv] at hi
  · rintro rfl
    exact side_some _ u

private theorem away_repair (r : S) (a : ↥(Sᶜ)) (x y : E → Bool) (b : Bool) (A B : Finset E)
    (hi : Connected (interior (sideGraph g S) r) (color x b ∪ A))
    (ho : Away (sideGraph g Sᶜ) (some a) (color y b ∪ B)) :
    Away g a.val (color (paint g S (fun _ : Unit => x) (fun _ => y) ()) b ∪
      univ.filter fun e => if (g e).1 ∈ S ∧ (g e).2 ∈ S then e ∈ A else e ∈ B) := by
  intro f hf u v hu hv
  have hn : a.val ∉ S := mem_compl.mp a.property
  have hne (i : V) (hi : i ∈ S) : i ≠ a.val := by rintro rfl; exact hn hi
  have hh : ∀ i j : S, f i.val = f j.val := by
    apply hi (fun i => f i.val)
    intro e he
    by_cases ha : (g e).1 ∈ S <;> by_cases hb : (g e).2 ∈ S <;>
      simp only [interior,sideGraph,sideVertex,ha,hb,↓reduceDIte]
    exact hf e (by simpa [paint,color,ha,hb] using he) (hne _ ha) (hne _ hb)
  let F : Option ↥(Sᶜ) → Bool := Option.elim' (f r.val) (fun i => f i.val)
  have eq (i : V) : F (sideVertex Sᶜ i) = f i := by
    by_cases h : i ∈ S
    · rw [side_none _ (by simpa using h)]
      exact hh r ⟨i,h⟩
    · simp [sideVertex,h,F]
  rw [← eq u,← eq v]
  refine ho F ?_ _ _ (mt (side_root a u).mp hu) (mt (side_root a v).mp hv)
  intro e he hi hj
  simp only [sideGraph,eq]
  by_cases h : (g e).1 ∈ S ∧ (g e).2 ∈ S
  · exact hh ⟨_,h.1⟩ ⟨_,h.2⟩
  · exact hf e (by simpa [paint,color,h] using he) (mt (side_root a _).mpr hi)
      (mt (side_root a _).mpr hj)

omit [Fintype E] in
private theorem sum_shores (S : Finset V) (f : V → ℝ) :
    ∑ v, f v = (∑ v : S, f v.val) + ∑ v : ↥(Sᶜ), f v.val := by
  rw [← sum_add_sum_compl S f]
  rw [sum_coe_sort S f,sum_coe_sort Sᶜ f]


/-- The four prices at a contracted vertex pay for the interior of a shore. -/
theorem RootedPrices.splice (r : S) (a : ↥(Sᶜ))
    (hi : OpenPrices (sideGraph g S))
    (ho : RootedPrices (sideGraph g Sᶜ) (some a)) : RootedPrices g a.val := by
  intro w hw C hC hu
  let inn (e : E) := (g e).1 ∈ S ∧ (g e).2 ∈ S
  let wi (e) := if inn e then w e else 0
  let wo (e) := if inn e then 0 else w e
  obtain ⟨P,hP,hr⟩ := hi wi (by intro e; dsimp [wi]; split <;> simp [hw])
    (fun v => C v.val) (fun v => by rw [side_star]; exact hC _)
  let D : Option ↥(Sᶜ) → (E → Bool) → ℝ := Option.elim' P (fun v => C v.val)
  obtain ⟨Q,hQ,hq⟩ := ho wo (by intro e; dsimp [wo]; split <;> simp [hw]) D (by
    rintro (_|v)
    · rw [other_root]; exact hP
    · rw [side_star]; exact hC _) hu
  rw [side_star] at hQ
  refine ⟨Q,hQ,?_⟩
  intro t ht
  obtain ⟨y,B,hy,he',hB,hcost⟩ := hq t (by rwa [side_star])
  rw [side_star] at he'
  obtain ⟨x,A,hx,he,hA,hprice⟩ := hr y (by rw [← other_root]; exact hy none)
  let z := paint g S (fun _ : Unit => x) (fun _ => y) ()
  let H := univ.filter fun e => if inn e then e ∈ A else e ∈ B
  have hz (v : S) : ∀ d ∈ star g v.val, z d = x d :=
    paint_left (X := fun _ : Unit => x) (Y := fun _ => y) (fun _ => he) () v
  have hl (v : ↥(Sᶜ)) : ∀ d ∈ star g v.val, z d = y d :=
    paint_right (X := fun _ : Unit => x) (Y := fun _ => y) () v
  refine ⟨z,H,?_,fun d hd => (hl a d hd).trans (he' d hd),
    fun b => away_repair r a x y b A B (hA r b) (hB b),?_⟩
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

#print axioms RootedPrices.splice

theorem rooted_pair (u : V) (hn : Fintype.card V = 2) : RootedPrices g u := by
  obtain ⟨v,hv⟩ : ∃ v, v ≠ u := by
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_ne u
  have hvu : univ = ({v,u} : Finset V) := by
    symm
    apply eq_univ_of_card
    rw [card_pair hv,hn]
  have hV (i : V) : i = v ∨ i = u := by
    have h := mem_univ i
    rwa [hvu,mem_insert,mem_singleton] at h
  have hs (a) : star g a = star g u := by
    ext d
    rw [star_mem_two hv hV a,star_mem_two hv hV u]
  intro w hw C hC h0
  refine ⟨C v,by rw [← hs v]; exact hC _,?_⟩
  intro y hy
  refine ⟨y,∅,fun i => by rwa [hs],fun d _ => rfl,?_,?_⟩
  · intro b f _ i j hi hj
    rw [(hV i).resolve_right hi,(hV j).resolve_right hj]
  · rw [sum_empty, mul_zero,zero_add,hvu,sum_pair hv,h0,add_zero]
    exact le_add_of_nonneg_left (sum_nonneg fun d _ => hw d)

#print axioms rooted_pair
end
end RailBridge.Paired
