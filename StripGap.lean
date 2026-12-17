import StripRates
import StripOrder
import StripScale
import StripCosts
import StripPathFrame

/-!
Three parallel lines give a lower bound of four thirds in the limit for tours.
Two parallel lines give a lower bound of three halves in the limit for paths.
Each instance has distinct sites, integral coordinates and one matrix for all specified levels.
Distances are ordinary Euclidean lengths without rounding.
-/

namespace StripGap
open Finset StandardSA TSPRealTours StretchRails

/-- The tour gap holds on three parallel lines in an integer square. -/
theorem cycle (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (f : Fin n → EuclideanSpace ℝ (Fin 2)) (b : ℕ) (x : Fin n → Fin n → ℝ),
        let D := fun u v => dist (f u) (f v)
        Function.Injective f ∧ (∀ v j, ∃ a : ℕ, a ≤ (n+1)^2 ∧ f v j = a) ∧
        0 < b ∧ (∀ v, f v 1 = 0 ∨ f v 1 = b ∨ f v 1 = 2*(b:ℝ)) ∧
        (∀ i : Fin 3, ∃ v, f v 1 = (b:ℝ)*i.val) ∧
        (n:ℝ) ≤ objective D x ∧
        (∀ a xs, IsTour a xs → (4/3-ε)*objective D x < pathCost D a xs a) ∧
        (∀ j : ℕ, (j:ℝ) ≤ δ*n → ∃ y, Feasible j y ∧ projection y = x) ∧
        (∀ r : ℕ, 1 ≤ r → (r:ℝ)^2 ≤ δ*n → ∃ y, StandardSOS.Feasible r y ∧ projection y = x) := by
  obtain ⟨W,δ,hw,hδ,N,hN⟩ := levels ε hε
  refine ⟨δ,hδ,N,?_⟩
  intro n hn
  obtain ⟨t,d,hw',ht,hd,hdt,hδt,hδd,hratio⟩ := hN n hn
  obtain ⟨h,l,p,x,hh,hcnt,hb,hp,hcover,hu,hx,hval,ha,hq⟩ := frame n t ht
  let S := site h (W:ℝ) l p
  let D := fun u v => dist (S u) (S v)
  let f := fun u => ((n:ℝ)+1) • S u
  let C := fun u v => dist (f u) (f v)
  have hW : 0 < (W:ℝ) := by exact_mod_cast hw
  obtain ⟨hi,hg,hy,h₁,ho,hpath⟩ := scaled hh hw hw' (by omega) l p hp hu
  have hline (v) : f v 1 = ((↑((n+1)*W) : ℝ))*(l v).val := by
    rw [show f v 1 = _ from hy v]
    push_cast
    rfl
  refine ⟨f,(n+1)*W,x,hi,hg,by positivity,?_,?_,?_,?_,?_,?_⟩
  · intro v
    rw [hline]
    generalize l v = i
    fin_cases i <;> norm_num [mul_comm]
  · intro i
    obtain ⟨v,hl,_⟩ := hcover i 0 (by omega)
    exact ⟨v,by rw [hline,hl]⟩
  · obtain ⟨y,hy,rfl⟩ := ha 0 (by omega)
    simpa only [Fintype.card_fin] using GraphHierarchy.lower C h₁ hy
  · intro a xs htour
    obtain ⟨φ,_,hs,hprice⟩ := prices hW.le l p hp
    have hcost := FractionalCuts.objective_support_gauge hx
      (c := graphDist h l p) (fun u v huv => by
        rw [graphDist,if_neg huv]
        exact le_max_left _ _) hval D φ hprice
    have hn₀ : 0 ≤ objective D x := by
      unfold objective
      exact mul_nonneg (by norm_num) (sum_nonneg fun u _ =>
        sum_nonneg fun v _ => mul_nonneg dist_nonneg (hx.nonneg u v))
    have hb' : objective D x ≤ (n:ℝ)+2*(2*(W:ℝ)+1)*boundaryCount h p := by
      change objective D x ≤ _ at hcost
      rw [Fintype.card_fin] at hcost
      linarith only [hs,hcost]
    have hgap := (hratio h _ _ (pathCost D a xs a) hh hb hn₀ hb').1 hcnt
      (tour_bound hW.le l p hp hcover htour)
    rw [ho,hpath,mul_left_comm]
    exact mul_lt_mul_of_pos_left hgap (by positivity)
  · intro j hj
    exact ha j (by exact_mod_cast hj.trans hδt)
  · intro r hr hr'
    have hrd : r^2 ≤ d^2 := by exact_mod_cast hr'.trans hδd
    exact hq d hd hdt r hr (by nlinarith)

/-- The path gap holds on two parallel lines with the two endpoints on the first line. -/
theorem path (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (f : Fin n → EuclideanSpace ℝ (Fin 2)) (b : ℕ) (e : Edge (Fin n))
          (z : Fin n → Fin n → ℝ),
        let s := e.1.1
        let t := e.1.2
        let D := fun u v => dist (f u) (f v)
        Function.Injective f ∧ (∀ v j, ∃ a : ℕ, a ≤ (n+1)^2 ∧ f v j = a) ∧
        0 < b ∧ (∀ v, f v 1 = 0 ∨ f v 1 = b) ∧ (∃ v, f v 1 = b) ∧
        f s 1 = 0 ∧ f t 1 = 0 ∧
        (∃ p : List (Fin n), p.Perm (List.finRange n) ∧ ∀ a b c d, [a,b,c,d].Sublist p →
          D a b + D c d ≤ D a c + D b d ∧ D a d + D b c ≤ D a c + D b d) ∧
        (n:ℝ)-1 ≤ objective D z ∧
        (∀ xs, (s :: (xs ++ [t])).Nodup → (∀ v, v ∈ s :: (xs ++ [t])) →
          (3/2-ε)*objective D z < pathCost D s xs t) ∧
        (∀ j : ℕ, (j:ℝ) ≤ δ*n → ∃ y, PathSystems.SA e j y ∧ projection y = z) ∧
        (∀ r : ℕ, 1 ≤ r → (r:ℝ)^2 ≤ δ*n → ∃ y, PathSystems.SOS e r y ∧ projection y = z) := by
  obtain ⟨W,δ,hw,hδ,N,hN⟩ := levels ε hε
  refine ⟨δ,hδ,N,?_⟩
  intro n hn
  obtain ⟨t,d,hw',ht,hd,hdt,hδt,hδd,hratio⟩ := hN n hn
  obtain ⟨h,l,p,e,x,hh,hcnt,hb,hp,hcover,honly,hu,ha,ha₀,hz,hz₁,hx,hfix,hval,hdrop⟩ :=
    StripPathGap.frame n t (by omega)
  let S := site h (W:ℝ) l p
  let D := fun u v => dist (S u) (S v)
  let f := fun u => ((n:ℝ)+1) • S u
  let C := fun u v => dist (f u) (f v)
  have hsym (u v) : D u v = D v u := dist_comm _ _
  obtain ⟨z,hzv,hsa,hq⟩ := hdrop D hsym
  have hW : 0 < (W:ℝ) := by exact_mod_cast hw
  obtain ⟨hi,hg,hy,h₁,ho,hpath⟩ := scaled hh hw hw' (by omega) l p hp hu
  have hline (v) : f v 1 = ((↑((n+1)*W) : ℝ))*(l v).val := by
    rw [show f v 1 = _ from hy v]
    push_cast
    rfl
  refine ⟨f,(n+1)*W,e,z,hi,hg,by positivity,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v
    have hv := honly v
    rw [hline]
    generalize l v = i at hv ⊢
    fin_cases i <;> norm_num at hv ⊢
    exact (hv rfl).elim
  · obtain ⟨v,hl,_⟩ := hcover 1 (by decide) 0 (by omega)
    exact ⟨v,by simp [hline,hl]⟩
  · simp [hline,ha]
  · simp [hline,hz]
  · obtain ⟨xs,hxs,hord⟩ := kalmanson hW l (fun u => (p u:ℝ) + off h p u) honly
    refine ⟨xs,hxs,?_⟩
    intro a b c d hd
    have he (u v) : dist (f u) (f v) = ((n:ℝ)+1) * D u v :=
      (dist_smul₀ _ _ _).trans (by rw [Real.norm_of_nonneg (by positivity)])
    simp only [he,← mul_add]
    have hh := hord a b c d hd
    exact ⟨mul_le_mul_of_nonneg_left hh.1 (by positivity),
      mul_le_mul_of_nonneg_left hh.2 (by positivity)⟩
  · obtain ⟨y,hy,rfl⟩ := hsa 0 (by omega)
    simpa only [Fintype.card_fin] using PathSystems.lower hy C (fun _ _ => dist_comm _ _) h₁
  · intro xs hnd hmem
    obtain ⟨φ,hφ,hs,hprice⟩ := prices hW.le l p hp
    have hcost := FractionalCuts.path_support_gauge hx
      (c := graphDist h l p) (fun u v huv => by
        rw [graphDist,if_neg huv]
        exact le_max_left _ _)
      (fun u v => by
        by_cases he : u = v
        · rw [he]
        rw [graphDist,if_neg he,graphDist,if_neg (Ne.symm he),ThetaMetric.dist_symm])
      e.1.1 e.1.2 hfix (by rw [Fintype.card_fin]; exact hval) D hsym φ hφ hprice
    have hn₀ : 0 ≤ objective D z := by
      obtain ⟨y,hy,rfl⟩ := hsa 0 (by omega)
      rw [PathSystems.unordered_objective D hsym]
      exact sum_nonneg fun a _ => mul_nonneg dist_nonneg (hy.heldKarp.1 a)
    have hb' : objective D z ≤ (n:ℝ)+2*(2*(W:ℝ)+1)*boundaryCount h p := by
      change FractionalCuts.objective D z ≤ _
      rw [Fintype.card_fin] at hcost
      linarith only [hs,hcost,hzv]
    have hgap := (hratio h _ _ (pathCost D e.1.1 xs e.1.2) hh (by omega) hn₀ hb').2 hcnt
      (path_bound hW.le l p hp hcover ha ha₀ hz hz₁ hnd hmem)
    rw [ho,hpath,mul_left_comm]
    exact mul_lt_mul_of_pos_left hgap (by positivity)
  · intro j hj
    exact hsa j (by exact_mod_cast hj.trans hδt)
  · intro r hr hr'
    have hrd : r^2 ≤ d^2 := by exact_mod_cast hr'.trans hδd
    exact hq d hd hdt r hr (by nlinarith)

#print axioms cycle
#print axioms path

end StripGap
