import ChainCore
import PentagonExtreme

/-!
# A strict chain with one external contact on a proper suffix

Each of the five blocks has four cities. The bottom ports give one cycle.
The other ports give the other cycle of a decomposition of the complete quotient.
-/


namespace TightChain.OddSuffix
open Finset FractionalCuts
noncomputable section

abbrev Block (_i : Fin 5) := Fin 4
abbrev City := Σ i, Block i

local instance (i : Fin 5) : DecidableEq (Block i) := LinearOrder.toDecidableEq

def copies (u v : City) : ℕ :=
  if u.1 = v.1 then
    if (u.2 = 0 ∧ (v.2 = 1 ∨ v.2 = 3)) ∨ (v.2 = 0 ∧ (u.2 = 1 ∨ u.2 = 3)) then 1
    else if (u.2 = 2 ∧ (v.2 = 1 ∨ v.2 = 3)) ∨ (v.2 = 2 ∧ (u.2 = 1 ∨ u.2 = 3)) then 2
    else 0
  else if (u.2 = 0 ∧ v.2 = 0 ∧ (u.1 + 2 = v.1 ∨ v.1 + 2 = u.1)) ∨
    (u.2 = 1 ∧ v.2 = 3 ∧ u.1 + 1 = v.1) ∨
    (u.2 = 3 ∧ v.2 = 1 ∧ v.1 + 1 = u.1) then 1
  else 0

def point (u v : City) : ℝ := (copies u v : ℝ) / 2

private theorem symm : ∀ u v, point u v = point v u := by
  have h : ∀ u v, copies u v = copies v u := by decide +kernel
  exact fun u v => by rw [point,point,h]

private theorem diag : ∀ u, point u u = 0 := by
  have h : ∀ u, copies u u = 0 := by decide +kernel
  simp [point,h]

private theorem row : ∀ u, ∑ v, point u v = 2 := by
  have h : ∀ u, ∑ v, copies u v = 4 := by decide +kernel
  intro u
  simp only [point,← sum_div,← Nat.cast_sum,h]
  norm_num

theorem tight (i) (w : Block i) : cutWeight point
    ((univ.filter fun t : Block i => w ≤ t).image (Sigma.mk i : Block i → City)) = 2 := by
  refine tight_suffixes_of_armUp_hout (W := Block) symm diag row ?_ i w
  rintro ⟨j,a⟩ ha
  have h : ∀ (j : Fin 5) (a : Fin 4), a ≠ ⊤ →
      (∑ t : Fin 4, if a < t then copies ⟨j,a⟩ ⟨j,t⟩ else 0) = 2 := by decide +kernel
  rw [sum_armUp_eq (W := Block)]
  have hh := h j a ((exists_armUp_iff_ne_top (W := Block) j a).mp ha)
  have h0 (t : Block j) : (if a < t then point ⟨j,a⟩ ⟨j,t⟩ else 0) =
      ((if a < t then copies ⟨j,a⟩ ⟨j,t⟩ else 0 : ℕ) : ℝ) / 2 := by
    split <;> simp [point]
  simp_rw [h0]
  rw [← sum_div,← Nat.cast_sum,hh]
  norm_num

theorem bundle (i j : Fin 5) (hne : i ≠ j) : bundleMass point i j = 1/2 := by
  have h : ∀ i j : Fin 5, i ≠ j →
      (∑ a : Fin 4, ∑ b : Fin 4, copies ⟨i,a⟩ ⟨j,b⟩) = 1 := by decide +kernel
  simp only [bundleMass,point,← sum_div,← Nat.cast_sum,h i j hne,Nat.cast_one]

theorem strict (S : Finset (Fin 5)) (ha : 2 ≤ S.card) (hb : 2 ≤ Sᶜ.card) :
    cutWeight point (armUnion Block S) = 3 := by
  have hpair (T : Finset (Fin 5)) (h : T.card = 2) :
      cutWeight point (armUnion Block T) = 3 := by
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    have he := cutWeight_armUnion_pair symm hn
    rw [bundle _ _ hn, cutWeight_armUnion_singleton i (tight i),
      cutWeight_armUnion_singleton j (tight j)] at he
    linarith
  by_cases h : S.card = 2
  · exact hpair _ h
  rw [← cutWeight_compl symm,armUnion_compl]
  apply hpair
  rw [card_compl,Fintype.card_fin] at hb ⊢
  omega

theorem feasible : SubtourFeasible point :=
  arm_union_subtourFeasible symm diag (fun _ _ => by unfold point; positivity) row tight
    (fun S ha hb => by rw [strict S ha hb]; norm_num)

#print axioms feasible


/-!
# The support and tight suffixes give the example

Two odd cycles give the external edge weights.
The higher neighbors at each city then give the internal edge weights.
-/


private def a (i : Fin 5) : City := ⟨i,0⟩
private def b (i : Fin 5) : City := ⟨i,1⟩
private def c (i : Fin 5) : City := ⟨i,2⟩
private def d (i : Fin 5) : City := ⟨i,3⟩

private theorem odd_zero (f : Fin 5 → ℝ) (s : Fin 5)
    (h : ∀ i, f i + f (i+s) = 0) (i : Fin 5) : f i = 0 := by
  have h5 : ∀ i s : Fin 5, i+s+s+s+s+s = i := by decide
  have h4 := h (i+s+s+s+s)
  rw [h5] at h4
  linarith [h i,h (i+s),h (i+s+s),h (i+s+s+s)]

private theorem unique {y : City → City → ℝ} (hy : SubtourFeasible y)
    (hs : ∀ i j, 0 < y i j → 0 < point i j)
    (ht : ∀ i (w : Block i), cutWeight y
      ((univ.filter fun t : Block i => w ≤ t).image (Sigma.mk i : Block i → City)) = 2) :
    y = point := by
  let z : City → City → ℝ := fun u v => y u v - point u v
  have hz (u v) : z u v = z v u := by simp only [z,hy.symm v u,feasible.symm v u]
  have h0 (u v) (h : copies u v = 0) : z u v = 0 := by
    have hp : point u v = 0 := by simp [point,h]
    have hn : y u v ≤ 0 := le_of_not_gt fun hh => (hs u v hh).ne hp.symm
    exact sub_eq_zero.mpr ((hn.antisymm (hy.nonneg u v)).trans hp.symm)
  have hout (i : Fin 5) (u : Block i) (hu : u ≠ ⊤) :
      (∑ v : Block i, if u < v then z ⟨i,u⟩ ⟨i,v⟩ else 0) = 0 := by
    have hp : Function.Injective (Sigma.mk i : Block i → City) := fun _ _ h => by cases h; rfl
    have step (v : Block i) : (if u < v then z ⟨i,u⟩ ⟨i,v⟩ else 0) =
        (if u < v then y ⟨i,u⟩ ⟨i,v⟩ else 0) -
        (if u < v then point ⟨i,u⟩ ⟨i,v⟩ else 0) := by split <;> simp [z]
    simp_rw [step]
    rw [sum_sub_distrib]
    rw [leg_outgoing hy _ hp (ht i) u hu,leg_outgoing feasible _ hp (tight i) u hu,sub_self]
  have hpiece (i) : z (a i) (b i) + z (a i) (d i) = 0 ∧
      z (b i) (c i) = 0 ∧ z (c i) (d i) = 0 := by
    have hac := h0 (a i) (c i) (by simp [copies,a,c])
    have hbd := h0 (b i) (d i) (by simp [copies,b,d])
    have hp := hout i 0 (show (0 : Fin 4) ≠ ⊤ by decide)
    have hq := hout i 1 (show (1 : Fin 4) ≠ ⊤ by decide)
    have hr := hout i 2 (show (2 : Fin 4) ≠ ⊤ by decide)
    unfold a b c d at *
    simp [Fin.sum_univ_four,Block,hac,hbd, show (1:Fin 4) < 2 by decide,
      show (2:Fin 4) < 3 by decide, show ¬ (2:Fin 4) < 1 by decide] at hp hq hr
    exact ⟨hp,hq,hr⟩
  have hrow (u : City) (S : Finset City) (h : ∀ v, copies u v ≠ 0 → v ∈ S) :
      (∑ v ∈ S, z u v) = 0 := by
    rw [sum_subset (subset_univ S) (fun v _ hv => h0 _ _ (by_contra fun hne => hv (h v hne)))]
    simp only [z,sum_sub_distrib,hy.row_sum,feasible.row_sum,sub_self]
  have ha : ∀ i v, copies (a i) v ≠ 0 →
      v ∈ ({b i,d i,a (i+2),a (i+3)} : Finset City) := by decide +kernel
  have hb : ∀ i v, copies (b i) v ≠ 0 →
      v ∈ ({a i,c i,d (i+1)} : Finset City) := by decide +kernel
  have hd : ∀ i v, copies (d i) v ≠ 0 →
      v ∈ ({a i,c i,b (i+4)} : Finset City) := by decide +kernel
  have hb' (i) : z (a i) (b i) + z (b i) (d (i+1)) = 0 := by
    have h := hrow _ _ (hb i)
    rw [sum_insert (by simp [a,c,d]),sum_insert (by simp [c,d]),sum_singleton,
      hz (b i) (a i),(hpiece i).2.1,zero_add] at h
    exact h
  have hd' (i) : z (a (i+1)) (d (i+1)) + z (b i) (d (i+1)) = 0 := by
    have h := hrow _ _ (hd (i+1))
    have h5 : ∀ i : Fin 5, i+1+4 = i := by decide
    rw [sum_insert (by simp [a,c,b]),sum_insert (by simp [c,b]),sum_singleton,
      h5,hz (d _) (a _),hz (d _) (c _),hz (d _) (b _),(hpiece _).2.2,zero_add] at h
    exact h
  have hbot (i) : z (a i) (a (i+2)) = 0 := by
    refine odd_zero (fun t => z (a t) (a (t+2))) 2 ?_ i
    intro j
    have h := hrow _ _ (ha (j+2))
    have h5 : ∀ i : Fin 5, i+2+3 = i := by decide
    rw [sum_insert (by simp [b,d,a]),sum_insert (by simp [d,a]),
      sum_insert ((show ∀ i : Fin 5, a (i+2) ∉ ({a (i+3)} : Finset City) by decide) (j+2)),
      sum_singleton,h5,hz (a (j+2)) (a j)] at h
    linarith only [h,(hpiece (j+2)).1]
  have hcap (i) : z (b i) (d (i+1)) = 0 := by
    refine odd_zero (fun t => z (b t) (d (t+1))) 1 ?_ i
    intro j
    linarith only [(hpiece (j+1)).1,hb' (j+1),hd' j]
  have hab (i) : z (a i) (b i) = 0 := by linarith only [hb' i,hcap i]
  have had (i) : z (a i) (d i) = 0 := by linarith only [hab i,(hpiece i).1]
  have hc : ∀ i v, copies (c i) v ≠ 0 →
      v ∈ ({b i,d i} : Finset City) := by decide +kernel
  have hu : ∀ u : City, ∃ i, u = a i ∨ u = b i ∨ u = c i ∨ u = d i := by
    rintro ⟨i,u⟩
    refine ⟨i,?_⟩
    change Fin 4 at u
    fin_cases u <;> simp [a,b,c,d]
  funext u v
  suffices z u v = 0 from sub_eq_zero.mp this
  by_cases he : copies u v = 0
  · exact h0 u v he
  obtain ⟨i,rfl|rfl|rfl|rfl⟩ := hu u
  · have hm := ha i v he
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact hab i
    · exact had i
    · exact hbot i
    rw [hz]
    have h := hbot (i+3)
    rwa [(show ∀ i : Fin 5, i+3+2 = i by decide) i] at h
  · have hm := hb i v he
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · rw [hz,hab]
    · exact (hpiece i).2.1
    exact hcap i
  · have hm := hc i v he
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · rw [hz,(hpiece i).2.1]
    exact (hpiece i).2.2
  · have hm := hd i v he
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · rw [hz,had]
    · rw [hz,(hpiece i).2.2]
    rw [hz]
    have h := hcap (i+4)
    rwa [(show ∀ i : Fin 5, i+4+1 = i by decide) i] at h

theorem extreme : point ∈ Set.extremePoints ℝ {y | SubtourFeasible y} := by
  obtain ⟨y,hy,_,hs,ht⟩ := extreme_on_support feasible point
  exact unique hy.1 hs (fun i w => ht _ (tight i w)) ▸ hy

#print axioms extreme

/-!
# The upper two cities have one quotient edge

Count the external edge copies. The other three copies of the cut stay in the block.
-/


theorem one_contact (i : Fin 5) :
    let S := (univ.filter fun t : Block i => 2 ≤ t).image (Sigma.mk i : Block i → City)
    S.card = 2 ∧ cutWeight point S = 2 ∧
      ((S ×ˢ (armUnion Block {i})ᶜ).filter fun p => 0 < point p.1 p.2) =
        {(⟨i,3⟩,⟨i+4,1⟩)} ∧ point ⟨i,3⟩ ⟨i+4,1⟩ = 1/2 ∧
      crossWeight point S (armUnion Block {i})ᶜ = 1/2 := by
  intro S
  have hx : ∀ (j : Fin 5) (u : Fin 4) (w : City),
      (2 ≤ u ∧ w.1 ≠ j ∧ 0 < copies ⟨j,u⟩ w) ↔ u = 3 ∧ w = ⟨j+4,1⟩ := by decide +kernel
  have hw (u : City) : u ∈ (armUnion Block {i})ᶜ ↔ u.1 ≠ i := by simp [armUnion]
  have he : ((S ×ˢ (armUnion Block {i})ᶜ).filter fun p => 0 < point p.1 p.2) =
      {(⟨i,3⟩,⟨i+4,1⟩)} := by
    ext ⟨v,w⟩
    have hp (u : City) : 0 < point u w ↔ 0 < copies u w := by
      rw [point,div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 2),Nat.cast_pos]
    simp only [mem_filter,mem_product,hw,hp,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hv,hn⟩,h⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      obtain ⟨rfl,rfl⟩ := (hx i t w).mp ⟨(mem_filter.mp ht).2,hn,h⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      obtain ⟨ht,hn,h⟩ := (hx i 3 ⟨i+4,1⟩).mpr ⟨rfl,rfl⟩
      exact ⟨⟨mem_image.mpr ⟨3,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩,hn⟩,h⟩
  have hv : point ⟨i,3⟩ ⟨i+4,1⟩ = 1/2 := by
    rw [point,(show ∀ j : Fin 5, copies ⟨j,3⟩ ⟨j+4,1⟩ = 1 by decide) i,Nat.cast_one]
  refine ⟨?_,tight i 2,he,hv,?_⟩
  · unfold S
    rw [card_image_of_injective _ (show
        Function.Injective (Sigma.mk i : Block i → City) from fun _ _ h => by cases h; rfl)]
    exact (show (univ.filter fun t : Fin 4 => 2 ≤ t).card = 2 by decide)
  rw [crossWeight, ← sum_product']
  have hh := sum_subset (filter_subset (fun p => 0 < point p.1 p.2) (S ×ˢ (armUnion Block {i})ᶜ))
    (f := fun p => point p.1 p.2) (fun p h hn => le_antisymm (le_of_not_gt
      (fun hp => hn (mem_filter.mpr ⟨h,hp⟩))) (feasible.nonneg _ _))
  rw [← hh,he,sum_singleton]
  exact hv

#print axioms one_contact

end
end TightChain.OddSuffix
