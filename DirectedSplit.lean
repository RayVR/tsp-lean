import DirectedSystems
import PathSplitLift

/-!
Boolean assignment cycles give directed sum-of-squares witnesses.
-/

namespace DirectedGap

open Finset Localizing PathSplitSquares

noncomputable section

variable {Ω : Type*} {V : Type} [Fintype V] [LinearOrder V]

/-- The square-free monomial for a set of directed arcs. -/
def cycleMonomial (x : V → V → Ω → ℝ) (S : Finset (V × V)) : Ω → ℝ :=
  ∏ e ∈ S, x e.1 e.2

/-- Truncate assignment moments at the directed order bound. -/
def cycleMoments (d : ℕ) (mu : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (x : V → V → Ω → ℝ) (S : Finset (V × V)) : ℝ :=
  if S.card ≤ 2 * d then mu (cycleMonomial x S) else 0

private theorem prod_union_idem {E : Type*} [DecidableEq E]
    (f : E → Ω → ℝ) (hidem : ∀ e, f e * f e = f e) (S T : Finset E) :
    (∏ e ∈ S ∪ T, f e) = (∏ e ∈ S, f e) * ∏ e ∈ T, f e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
      by_cases het : e ∈ T
      · have hu : insert e S ∪ T = S ∪ T := by ext z; simp [het]
        have heU : e ∈ S ∪ T := mem_union_right S het
        have hfix : f e * (∏ z ∈ S ∪ T, f z) = ∏ z ∈ S ∪ T, f z := by
          calc
            _ = f e * (f e * ∏ z ∈ (S ∪ T).erase e, f z) := by
              rw [mul_prod_erase (S ∪ T) f heU]
            _ = f e * ∏ z ∈ (S ∪ T).erase e, f z := by rw [← mul_assoc,hidem]
            _ = _ := mul_prod_erase (S ∪ T) f heU
        rw [hu,prod_insert he]
        calc
          _ = f e * (∏ z ∈ S ∪ T, f z) := hfix.symm
          _ = f e * ((∏ z ∈ S, f z) * ∏ z ∈ T, f z) := by rw [← ih]
          _ = _ := by rw [mul_assoc]
      · rw [insert_union,prod_insert (by simp [he,het]),prod_insert he,ih]
        ring

omit [Fintype V] in
private theorem monomial_union (x : V → V → Ω → ℝ)
    (hbool : ∀ u v, x u v * x u v = x u v) (S T : Finset (V × V)) :
    cycleMonomial x (S ∪ T) = cycleMonomial x S * cycleMonomial x T :=
  by
    simpa [cycleMonomial] using
      prod_union_idem (fun e : V × V => x e.1 e.2) (fun e => hbool e.1 e.2) S T

omit [Fintype V] in
private theorem monomial_insert (x : V → V → Ω → ℝ)
    (hbool : ∀ u v, x u v * x u v = x u v) (e : V × V) (S : Finset (V × V)) :
    cycleMonomial x (insert e S) = cycleMonomial x S * x e.1 e.2 := by
  rw [show insert e S = S ∪ {e} by ext z; simp [or_comm],monomial_union x hbool]
  simp [cycleMonomial]

omit [Fintype V] in
private theorem monomial_mem (degree : DegreeSystem Ω) (q : ℕ)
    (x : V → V → Ω → ℝ) (hx : ∀ u v, x u v ∈ degree.space q)
    (S : Finset (V × V)) :
    cycleMonomial x S ∈ degree.space (q * S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa [cycleMonomial] using degree.const_mem 1
  | @insert e S he ih =>
      rw [cycleMonomial,prod_insert he,card_insert_of_not_mem he,Nat.mul_add]
      simpa [Nat.mul_one,mul_comm] using degree.mul_mem ih (hx e.1 e.2)

omit [Fintype V] [LinearOrder V] in
private theorem moment_eq {d : ℕ} {mu : (Ω → ℝ) →ₗ[ℝ] ℝ}
    {x : V → V → Ω → ℝ} {S : Finset (V × V)} (hS : S.card ≤ 2*d) :
    cycleMoments d mu x S = mu (cycleMonomial x S) := if_pos hS

omit [Fintype V] in
private theorem quadratic_identity (mu : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (x : V → V → Ω → ℝ) (hbool : ∀ u v, x u v * x u v = x u v)
    {I : Type*} [Fintype I] (S : I → Finset (V × V)) (c : I → ℝ) (g : Ω → ℝ) :
    (∑ i : I, ∑ j : I, c i * c j * mu (cycleMonomial x (S i ∪ S j) * g)) =
      mu ((∑ i : I, c i • cycleMonomial x (S i)) ^ 2 * g) := by
  calc
    _ = mu (∑ i : I, ∑ j : I,
        (c i * c j) • (cycleMonomial x (S i ∪ S j) * g)) := by
      simp only [map_sum,LinearMapClass.map_smul,smul_eq_mul]
    _ = _ := by
      apply congrArg mu
      funext ω
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,Pi.mul_apply,
        monomial_union x hbool,sum_mul,mul_sum]
      rw [pow_two,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] in
private theorem combination_mem (degree : DegreeSystem Ω) (q d : ℕ)
    (x : V → V → Ω → ℝ) (hx : ∀ u v, x u v ∈ degree.space q)
    {I : Type*} [Fintype I] (S : I → Finset (V × V)) (c : I → ℝ)
    (hS : ∀ i, (S i).card ≤ d) :
    (∑ i : I, c i • cycleMonomial x (S i)) ∈ degree.space (q*d) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact degree.mono (Nat.mul_le_mul_left q (hS i)) (monomial_mem degree q x hx (S i))

private theorem mul_idem_square {f g : Ω → ℝ} (hg : g*g = g) :
    f^2*g = (f*g)^2 := by
  funext ω
  have h := congrFun hg ω
  simp only [Pi.mul_apply,Pi.pow_apply] at h ⊢
  nlinarith

omit [LinearOrder V] in
private theorem flow_eq_of_divergence_zero (color : V → Bool)
    (x : V → V → Ω → ℝ) (hdiv : ∀ ω u, divergence x u ω = 0) :
    flow color true false x = flow color false true x := by
  funext ω
  have hsum : (∑ u : V, if color u = true then divergence x u ω else 0) = 0 := by
    apply sum_eq_zero
    intro u _
    split_ifs <;> simp [hdiv]
  have hout :
      (∑ u : V, if color u = true then ∑ v : V, x u v ω else 0) =
        ∑ u : V, ∑ v : V, if color u = true then x u v ω else 0 := by
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : color u = true <;> simp [hu]
  have hin :
      (∑ u : V, if color u = true then ∑ v : V, x v u ω else 0) =
        ∑ u : V, ∑ v : V, if color v = true then x u v ω else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : color u = true <;> simp [hu]
  have hdivsum : (∑ u : V, if color u = true then divergence x u ω else 0) =
      (∑ u : V, if color u = true then ∑ v : V, x u v ω else 0) -
        ∑ u : V, if color u = true then ∑ v : V, x v u ω else 0 := by
    unfold divergence
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : color u = true <;> simp [hu]
  rw [hdivsum,hout,hin] at hsum
  unfold flow
  have hpart (u v : V) :
      (if color u = true then x u v ω else 0) -
          (if color v = true then x u v ω else 0) =
        (if color u = true ∧ color v = false then x u v ω else 0) -
          (if color u = false ∧ color v = true then x u v ω else 0) := by
    cases hu : color u <;> cases hv : color v <;> simp [hu,hv]
  simp_rw [← sum_sub_distrib,hpart] at hsum
  simp only [sum_sub_distrib] at hsum
  exact sub_eq_zero.mp hsum

omit [LinearOrder V] in
private theorem outMass_linear_cycle (mu : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (q : Ω → ℝ) (color : V → Bool) (x : V → V → Ω → ℝ) :
    outMass color (fun u v => mu (q*x u v)) =
      mu (fun ω => q ω * outMass color (fun u v => x u v ω)) := by
  unfold outMass
  have hterm (u v : V) :
      (if color u=true ∧ color v=false then mu (q*x u v) else 0) =
        mu (q * (if color u=true ∧ color v=false then x u v else 0)) := by
    by_cases h : color u=true ∧ color v=false
    · simp [h]
    · simp only [if_neg h,mul_zero,map_zero]
  simp_rw [hterm,← map_sum]
  apply congrArg mu
  funext ω
  simp only [Finset.sum_apply,Pi.mul_apply]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : color u=true ∧ color v=false <;> simp [h]

private theorem directed_cut_square_nonneg
    (degree : DegreeSystem Ω) (mu : (Ω → ℝ) →ₗ[ℝ] ℝ) (d q : ℕ)
    (hpositive : ∀ z ∈ degree.space (d+q), 0 ≤ mu (z^2))
    (color : V → Bool) (a b : V) (ha : color a = true) (hb : color b = false)
    (x p : V → V → Ω → ℝ)
    (hx : ∀ u v, x u v ∈ degree.space q) (hp : ∀ u v, p u v ∈ degree.space q)
    (hpBool : ∀ u v, p u v*p u v = p u v)
    (hqBool : ∀ u v, (x u v-p u v)*(x u v-p u v) = x u v-p u v)
    (hdivP : ∀ ω u, divergence p u ω = if u=a then 1 else if u=b then -1 else 0)
    (hdivQ : ∀ ω u, divergence (fun u v => x u v-p u v) u ω =
      if u=a then -1 else if u=b then 1 else 0)
    (hdivX : ∀ ω u, divergence x u ω = 0)
    (h : Ω → ℝ) (hh : h ∈ degree.space d) :
    0 ≤ mu (h^2 * (fun ω => outMass (V := V) color (fun u v => x u v ω) - 1)) := by
  have hbase := cut_slack_square_nonneg degree mu d q hpositive color a b ha hb x p hx hp
    hpBool hqBool hdivP hdivQ h hh
  have hflow := flow_eq_of_divergence_zero color x hdivX
  have hid : unorderedCut color x - 2 =
      (2 : ℝ) • (fun ω => outMass (V := V) color (fun u v => x u v ω) - 1) := by
    rw [unorderedCut_eq_directedCut]
    funext ω
    have heq := congrFun hflow ω
    simp only [Pi.sub_apply,Pi.ofNat_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    change flow color true false x ω + flow color false true x ω - 2 =
      2 * (flow color true false x ω - 1)
    linarith
  rw [hid] at hbase
  have hscale : h^2 * ((2 : ℝ) •
      (fun ω => outMass (V := V) color (fun u v => x u v ω) - 1)) =
      (2 : ℝ) • (h^2 *
        (fun ω => outMass (V := V) color (fun u v => x u v ω) - 1)) := by
    ext ω
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.ofNat_apply]
    ring
  rw [hscale,map_smul] at hbase
  norm_num only [smul_eq_mul] at hbase
  linarith

/-- Boolean directed cycles and path splitters give a directed SOS witness. -/
theorem cycle_feasible (d q : ℕ) (hd : 1 ≤ d)
    (degree : DegreeSystem Ω) (mu : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hnorm : mu 1 = 1) (hpositive : ∀ z ∈ degree.space (q*d), 0 ≤ mu (z^2))
    (x : V → V → Ω → ℝ) (hx : ∀ u v, x u v ∈ degree.space q)
    (hbool : ∀ u v, x u v*x u v = x u v)
    (hloop : ∀ u, x u u = 0)
    (hout : ∀ ω u, ∑ v, x u v ω = 1) (hin : ∀ ω u, ∑ v, x v u ω = 1)
    (hsplit : ∀ color : V → Bool, (∃ a b, color a ≠ color b) →
      ∃ a b p, color a=true ∧ color b=false ∧
        (∀ u v, p u v ∈ degree.space q) ∧
        (∀ u v, p u v*p u v = p u v) ∧
        (∀ u v, (x u v-p u v)*(x u v-p u v) = x u v-p u v) ∧
        (∀ ω u, divergence p u ω = if u=a then 1 else if u=b then -1 else 0) ∧
        ∀ ω u, divergence (fun u v => x u v-p u v) u ω =
          if u=a then -1 else if u=b then 1 else 0) :
    DirectedSOS (V := V) d (cycleMoments d mu x) := by
  have hqd : q*(d-1)+q = q*d := by
    calc
      q*(d-1)+q = q*(d-1)+q*1 := by simp
      _ = q*((d-1)+1) := (Nat.mul_add _ _ _).symm
      _ = q*d := by rw [Nat.sub_add_cancel hd]
  have hpsd : PSD d (cycleMoments d mu x) := by
    intro I _ S c hS
    have hc (i j : I) : (S i ∪ S j).card ≤ 2*d :=
      (card_union_le _ _).trans ((Nat.add_le_add (hS i) (hS j)).trans (by omega))
    simp_rw [moment_eq (hc _ _)]
    rw [show (∑ i : I, ∑ j : I, c i*c j*mu (cycleMonomial x (S i ∪ S j))) =
      mu ((∑ i : I, c i • cycleMonomial x (S i))^2) by
        simpa only [mul_one] using quadratic_identity mu x hbool S c (1 : Ω → ℝ)]
    exact hpositive _ (combination_mem degree q d x hx S c hS)
  have hstep : PSD (d-1+1) (cycleMoments d mu x) := by rwa [Nat.sub_add_cancel hd]
  refine ⟨?_,?_,hpsd,psd_insert hstep,psd_sub_insert hstep,?_,?_⟩
  · rw [moment_eq (by simp),cycleMonomial]
    simpa using hnorm
  · intro S hS
    exact if_neg (by omega)
  · intro S hS u
    have hbase : S.card ≤ 2*d := by omega
    have hins (a b : V) : cycleMoments d mu x (insert (a,b) S) =
        mu (cycleMonomial x S * x a b) := by
      rw [moment_eq ((card_insert_le _ _).trans (by omega)),monomial_insert x hbool]
    simp_rw [hins,← map_sum,moment_eq hbase]
    refine ⟨?_,?_,?_⟩
    · rw [hloop u]
      simp
    · apply congrArg mu
      funext ω
      simp only [Finset.sum_apply,Pi.mul_apply,← mul_sum,hout ω u,mul_one]
    · apply congrArg mu
      funext ω
      simp only [Finset.sum_apply,Pi.mul_apply,← mul_sum,hin ω u,mul_one]
  · intro color hcolor I _ S c hS
    obtain ⟨a,b,p,ha,hb,hp,hpBool,hqBool,hdivP,hdivQ⟩ := hsplit color hcolor
    have hc (i j : I) : (S i ∪ S j).card < 2*d :=
      (card_union_le _ _).trans_lt ((Nat.add_le_add (hS i) (hS j)).trans_lt (by omega))
    have heq (i j : I) :
        outMass (V := V) color (fun u v => cycleMoments d mu x (insert (u,v) (S i ∪ S j))) -
            cycleMoments d mu x (S i ∪ S j) =
          mu (cycleMonomial x (S i ∪ S j) *
            (fun ω => outMass (V := V) color (fun u v => x u v ω) - 1)) := by
      have hins (u v : V) : cycleMoments d mu x (insert (u,v) (S i ∪ S j)) =
          mu (cycleMonomial x (S i ∪ S j) * x u v) := by
        rw [moment_eq ((card_insert_le _ _).trans (hc i j)),monomial_insert x hbool]
      simp_rw [hins]
      rw [outMass_linear_cycle,moment_eq (hc i j).le,← mu.map_sub]
      apply congrArg mu
      funext ω
      simp only [Pi.sub_apply,Pi.mul_apply]
      ring
    simp_rw [heq]
    rw [quadratic_identity mu x hbool S c
      (fun ω => outMass (V := V) color (fun u v => x u v ω) - 1)]
    apply directed_cut_square_nonneg degree mu (q*(d-1)) q
    · rwa [hqd]
    · exact ha
    · exact hb
    · exact hx
    · exact hp
    · exact hpBool
    · exact hqBool
    · exact hdivP
    · exact hdivQ
    · intro ω u
      unfold divergence
      rw [hout ω u,hin ω u]
      norm_num
    · exact combination_mem degree q (d-1) x hx S c hS

#print axioms cycle_feasible

end

end DirectedGap
