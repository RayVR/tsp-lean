import ThetaSA
import ThetaSOS
import StretchRails

/-!
The three paths start as fixed edges between the two parts.
In each part all distances are zero. Each path edge costs `h`.
Subdivision gives a vertex at each integer position without a change in the objective.
-/

namespace ThetaFrame
open Finset OddConditioning CliqueMoments ThetaMetric FractionalCuts LiftedSubtour

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  {k B t : ℕ} {σ : H × I → H × I}

omit [Fintype H] [Fintype I] [DecidableEq H] [DecidableEq I] in
/-- Hub distance depends only on the endpoint sides. -/
theorem hub_dist {W : Type} (h : ℕ) (lane : W → Fin 3) (side : W → Bool) (u v : W) :
    dist h lane (fun a => if side a then h else 0) u v =
      if side u = side v then 0 else (h : ℝ) := by
  have hp : (0:ℝ) ≤ h := Nat.cast_nonneg _
  by_cases he : lane u = lane v
  · rw [dist_same _ _ _ he]
    cases h1 : side u <;> cases h2 : side v <;> simp [Nat.dist]
  rw [dist_cross _ _ _ he]
  cases h1 : side u <;> cases h2 : side v <;>
    simp only [Bool.false_eq_true, ↓reduceIte,Nat.cast_zero,Bool.true_eq_false] <;>
    rw [min_def] <;> split_ifs <;> linarith

/-- The graph charge follows from degree two and six directed hub crossings. -/
theorem graph_base_value_of_cross {W : Type} [Fintype W] [DecidableEq W]
    {h : ℕ} (hh : 2 ≤ h) (lane : W → Fin 3) (side : W → Bool)
    (x : W → W → ℝ) (hd : ∀ u, x u u = 0) (hr : ∀ u, ∑ v, x u v = 2)
    (hcross : ∑ u, ∑ v ∈ univ.filter (fun v => side u ≠ side v), x u v = 6) :
    objective (StretchRails.graphDist h lane (fun u => if side u then h else 0)) x =
      Fintype.card W + 3 * ((h - 1 : ℕ) : ℝ) := by
  let c := fun r => dist r lane (fun u => if side u then r else 0)
  have hbase : objective (c (h - 1)) x = 3 * ((h - 1 : ℕ) : ℝ) := by
    unfold objective
    have he (u : W) :
        (∑ v, c (h - 1) u v * x u v) =
          ((h - 1 : ℕ) : ℝ) *
            ∑ v ∈ univ.filter (fun v => side u ≠ side v), x u v := by
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro v _
      dsimp only [c]
      rw [hub_dist]
      by_cases hs : side u = side v <;> simp [hs]
    simp_rw [he]
    rw [← mul_sum, hcross]
    ring
  have hedge (u v : W) :
      StretchRails.graphDist h lane (fun u => if side u then h else 0) u v * x u v =
        x u v + c (h - 1) u v * x u v := by
    by_cases huv : u = v
    · subst v
      simp [StretchRails.graphDist, hd]
    rw [StretchRails.graphDist, if_neg huv, ← one_add_mul]
    dsimp only [c]
    rw [hub_dist, hub_dist]
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    by_cases hs : side u = side v
    · simp [hs]
    rw [if_neg hs, if_neg hs, max_eq_right h1, Nat.cast_sub (by omega : 1 ≤ h),
      Nat.cast_one]
    ring
  unfold objective at hbase ⊢
  simp_rw [hedge, sum_add_distrib, hr]
  rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- All labels on the three paths give the same value before subdivision. -/
theorem Wide.base_value (hσ : Wide B σ) (k h : ℕ) (lane : City H I → Fin 3) :
    objective (dist h lane (fun u => if u.1.1 then h else 0))
        (fun u v => moment k (link σ) {(u,v)}) = 3 * (h : ℝ) := by
  let f : City H I → Bool := fun u => u.1.1
  let X := conditional (H := H) (I := I) k ∅
  have hc : (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), network σ X u v) = 6 := by
    rw [network_cut]
    norm_num [f,changes,localCut,railChanges,hσ.three]
  have hm (u v : City H I) : moment k (link σ) {(u,v)} = network σ X u v := by
    rw [show ({(u,v)} : Finset _) = insert (u,v) ∅ from rfl,
        moment_insert k hσ.separate,moment_empty,one_mul]
    rfl
  unfold objective
  have he (u) :
      (∑ v, dist h lane (fun a => if a.1.1 then h else 0) u v * moment k (link σ) {(u,v)}) =
        (h:ℝ) * ∑ v ∈ univ.filter (fun v => f u ≠ f v), network σ X u v := by
    rw [sum_filter,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [hm,hub_dist]
    by_cases hv : f u = f v <;> simp only [f] at hv <;> simp [f,hv]
  simp_rw [he]
  rw [← mul_sum,hc]
  ring

/-- The graph metric charges one unit for each city and one for each new path vertex. -/
theorem Wide.graph_base_value (hσ : Wide B σ) (hcard : Fintype.card I = 2*k+1)
    (hk : 0 < k) {h : ℕ} (hh : 2 ≤ h) (lane : City H I → Fin 3) :
    objective (fun u v => if u = v then 0 else
          max 1 (dist h lane (fun a => if a.1.1 then h else 0) u v))
        (fun u v => moment k (link σ) {(u,v)}) =
      Fintype.card (City H I) + 3 * ((h-1 : ℕ) : ℝ) := by
  let x := fun (u v : City H I) => moment k (link σ) {(u,v)}
  let c := fun r => dist r lane (fun a => if a.1.1 then r else 0)
  have hd (u : City H I) : x u u = 0 := moment_diag k hσ.separate ∅ u
  have hr (u : City H I) : ∑ v, x u v = 2 := by
    have hm := moment_row_sum hcard hσ.separate (S := ∅) (u := u) (by simpa using hk)
    rw [moment_empty,mul_one] at hm
    exact hm
  have he (u v : City H I) :
      (if u = v then 0 else max 1 (c h u v)) * x u v =
        x u v + c (h-1) u v * x u v := by
    by_cases huv : u = v
    · subst v
      simp [hd]
    rw [if_neg huv,← one_add_mul]
    dsimp only [c]
    rw [hub_dist,hub_dist]
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    by_cases hs : u.1.1 = v.1.1
    · simp [hs]
    rw [if_neg hs,if_neg hs,max_eq_right h1,Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one]
    ring
  have ht := hσ.base_value k (h-1) lane
  change (1 / 2 : ℝ) * ∑ u, ∑ v, c (h-1) u v * x u v = _ at ht
  change (1 / 2 : ℝ) * ∑ u, ∑ v,
    (if u = v then 0 else max 1 (c h u v)) * x u v = _
  simp_rw [he,sum_add_distrib,hr]
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith

/-- A choice of endpoint labels for all three fixed paths. -/
theorem Wide.ends (hσ : Wide B σ) (h : ℕ) :
    ∃ (lane : City H I → Fin 3) (a b : Fin 3 → City H I),
      (∀ i, lane (a i) = i ∧ lane (b i) = i ∧
        (if (a i).1.1 then h else 0) = 0 ∧ (if (b i).1.1 then h else 0) = h) ∧
      ∀ i, link σ (a i) = b i := by
  let T := tips σ univ
  let e : T ≃ Fin 3 := Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hσ.three)
  let lane : City H I → Fin 3 := fun u =>
    if h : (u.1.2,u.2) ∈ T then e ⟨_,h⟩ else 0
  let v := fun (z : Bool) i => ((z,(e.symm i).val.1),(e.symm i).val.2)
  have hv (z : Bool) (i : Fin 3) : lane (v z i) = i := by
    dsimp [lane,v]
    rw [dif_pos (e.symm i).property]
    exact e.apply_symm_apply i
  refine ⟨lane,v false,v true,fun i => ⟨hv _ _,hv _ _,rfl,rfl⟩,?_⟩
  intro i
  have he : σ (e.symm i).val = (e.symm i).val := (mem_filter.mp (e.symm i).property).2
  simp [link,v,he]

/-- A level-`t` moment covers all three paths at total cost `3*h`. -/
theorem Wide.stretch (hσ : Wide (2*t+4) σ) (hcard : Fintype.card I = 2*k+1)
    (ht : t < k) {h : ℕ} (hh : 2 ≤ h) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (l : W → Fin 3) (p : W → ℕ)
        (M : Finset (W × W) → ℝ), Signed t M ∧
      (∀ v, p v ≤ h) ∧ (∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j) ∧
      objective (dist h l p) (fun u v => M {(u,v)}) = 3 * (h : ℝ) ∧
      Fintype.card W = Fintype.card (City H I) + 3*(h-1) := by
  obtain ⟨lane,a,b,hend,hlink⟩ := hσ.ends h
  let pos : City H I → ℕ := fun u => if u.1.1 then h else 0
  have hpos (u) : pos u ≤ h := by dsimp [pos]; split <;> omega
  have hf (i : Fin 3) : moment k (link σ) {(a i,b i)} = 1 := by
    rw [← hlink i]
    exact (moment_insert_involution k hσ.separate ∅ (a i)).trans (moment_empty k _)
  obtain ⟨W,hW,hD,l,p,M,hm,hp,hcover,hval,hsize⟩ :=
    StretchRails.exists_stretched hh lane pos hpos a b hend (hσ.signed hcard ht) hf
  exact ⟨W,hW,hD,l,p,M,hm,hp,hcover,hval.trans (hσ.base_value k h lane),hsize⟩

/-- Each of the three links has value one in the two orientations at all degrees. -/
private theorem Wide.forced (hσ : Wide B σ) {d k : ℕ}
    {u v : City H I} (he : link σ u = v) :
    SubdivideSOS.Fixed d (moment k (link σ)) (u,v) := by
  intro S _
  rw [← he]
  exact moment_insert_involution k hσ.separate S u

/-- Two paths and one fixed endpoint edge give the cycle witness for the path problem. -/
theorem Wide.path_squares {d h : ℕ} (hσ : Wide (5*d+20) σ) (hb : Robust (5*d+20) σ)
    (hcard : Fintype.card I = 2*k+1) (hk : 2*(d+1) ≤ k) (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (l : W → Fin 3) (p : W → ℕ)
        (M : Finset (W × W) → ℝ) (s t : W), SubtourSquares.SubtourSOS d M ∧
      (∀ v, p v ≤ h) ∧
      (∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j) ∧
      l s = 2 ∧ p s = 0 ∧ l t = 2 ∧ p t = h ∧ M {(s,t)} = 1 ∧
      (∀ v, l v = 2 → p v = 0 ∨ p v = h) ∧
      StretchRails.InteriorUnique h l p ∧
      StretchRails.boundaryCount h p = Fintype.card (City H I) ∧
      objective (StretchRails.graphDist h l p) (fun u v => M {(u,v)}) =
        Fintype.card W + (h : ℝ) - 1 ∧
      Fintype.card W = Fintype.card (City H I) + 2*(h-1) := by
  obtain ⟨lane,a,b,hend,hlink⟩ := hσ.ends h
  let pos : City H I → ℕ := fun u => if u.1.1 then h else 0
  have hpos (u) : pos u ≤ h := by dsimp [pos]; split <;> omega
  have hbase (u) : pos u = 0 ∨ pos u = h := by dsimp [pos]; split <;> simp
  obtain ⟨W,hW,hD,l,p,M,s,t,hm,hp,hcover,hs,hs',ht,ht',hf,_,hl,hu,hc,_,hv,hn⟩ :=
    StretchRails.exists_stretched_two_sos hh hd lane pos hpos hbase a b hend
      (hσ.squares hb hcard hk) (fun i => hσ.forced (hlink i))
      (fun i => hσ.forced (by rw [← hlink i,hσ.involutive _]))
  refine ⟨W,hW,hD,l,p,M,s,t,hm,hp,hcover,hs,hs',ht,ht',
    (hf ∅ (by simp)).trans hm.norm,hl,hu,hc,?_,hn⟩
  rw [hv,hn,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hobj := hσ.graph_base_value hcard (by omega) hh lane
  change objective (StretchRails.graphDist h lane pos) _ = _ at hobj
  rw [hobj,Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one]
  ring

/-- An ordered square witness of unit cost for each city after subdivision. -/
theorem Wide.graph_squares {d h : ℕ} (hσ : Wide (5*d+20) σ) (hb : Robust (5*d+20) σ)
    (hcard : Fintype.card I = 2*k+1) (hk : 2*(d+1) ≤ k) (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (l : W → Fin 3) (p : W → ℕ)
        (M : Finset (W × W) → ℝ), SubtourSquares.SubtourSOS d M ∧
      (∀ v, p v ≤ h) ∧ (∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j) ∧
      objective (StretchRails.graphDist h l p) (fun u v => M {(u,v)}) = Fintype.card W ∧
      StretchRails.boundaryCount h p = Fintype.card (City H I) ∧
      StretchRails.InteriorUnique h l p ∧
      Fintype.card W = Fintype.card (City H I) + 3*(h-1) := by
  obtain ⟨lane,a,b,hend,hlink⟩ := hσ.ends h
  let pos : City H I → ℕ := fun u => if u.1.1 then h else 0
  have hpos (u) : pos u ≤ h := by dsimp [pos]; split <;> omega
  have hbase (u) : pos u = 0 ∨ pos u = h := by dsimp [pos]; split <;> simp
  obtain ⟨W,hW,hD,l,p,M,hm,hp,hcover,_,hv,hn',hu,hn⟩ :=
    StretchRails.exists_stretched_sos hh hd lane pos hpos hbase a b hend
      (hσ.squares hb hcard hk) (fun i => hσ.forced (hlink i))
      (fun i => hσ.forced (by rw [← hlink i,hσ.involutive _]))
  refine ⟨W,hW,hD,l,p,M,hm,hp,hcover,?_,hn',hu,hn⟩
  rw [hv,hn,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact hσ.graph_base_value hcard (by omega) hh lane

#print axioms Wide.path_squares
#print axioms Wide.graph_squares
#print axioms Wide.base_value
#print axioms Wide.graph_base_value
#print axioms Wide.ends
#print axioms Wide.stretch
#print axioms hub_dist
#print axioms graph_base_value_of_cross

end ThetaFrame
