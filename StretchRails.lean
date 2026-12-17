import ThetaMetric
import SubdivideSA
import SubdivideSOS

/-!
Subdivision adds each internal position on three forced rail edges.
-/

namespace StretchRails

open Finset LiftedSubtour FractionalCuts

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

private def addLane (i : Fin 3) (lane : V → Fin 3) : Option V → Fin 3
  | none => i
  | some v => lane v

private def addPos (z : ℕ) (pos : V → ℕ) : Option V → ℕ
  | none => z + 1
  | some v => pos v

/-- The graph distance gives unit cost to each distinct pair of zero distance. -/
def graphDist (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) (u v : V) : ℝ :=
  if u = v then 0 else max 1 (ThetaMetric.dist h lane pos u v)

/-- This count contains the vertices at the two rail boundaries. -/
def boundaryCount (h : ℕ) (pos : V → ℕ) : ℕ :=
  (univ.filter fun v => pos v = 0 ∨ pos v = h).card

/-- Each interior rail position contains at most one vertex. -/
def InteriorUnique (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) : Prop :=
  ∀ u v, 0 < pos u → pos u < h → lane u = lane v → pos u = pos v → u = v

def Certified (sos : Bool) (d : ℕ) (m : Finset (V × V) → ℝ) : Prop :=
  if sos then SubtourSquares.SubtourSOS d m else Signed d m

def Forced (sos : Bool) (d : ℕ) (m : Finset (V × V) → ℝ)
    (e : V × V) : Prop :=
  if sos then SubdivideSOS.Fixed d m e else m {e} = 1

private theorem sum_remove (x : V → ℝ) (b : V) :
    (∑ v : V, if v = b then 0 else x v) = (∑ v : V, x v) - x b := by
  calc
    _ = ∑ v : V, (x v - if v = b then x b else 0) := by
      apply sum_congr rfl
      intro v hv
      by_cases hvb : v = b <;> simp [hvb]
    _ = _ := by rw [sum_sub_distrib]; simp

private theorem double_sum_remove_pair (g : V → V → ℝ) {a b : V} (hab : a ≠ b) :
    (∑ u : V, ∑ v : V,
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 0 else g u v) =
      (∑ u : V, ∑ v : V, g u v) - g a b - g b a := by
  have hrow (u : V) :
      (∑ v : V, if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 0 else g u v) =
        (∑ v : V, g u v) - (if a = u then g a b else 0) -
          (if b = u then g b a else 0) := by
    by_cases hua : u = a
    · subst u
      have hEq :
          (∑ v : V, if (a = a ∧ v = b) ∨ (a = b ∧ v = a) then 0 else g a v) =
            ∑ v : V, if v = b then 0 else g a v := by
        apply sum_congr rfl
        intro v hv
        by_cases hvb : v = b <;> simp [hvb,hab]
      rw [hEq,sum_remove]
      simp [hab,hab.symm]
    · by_cases hub : u = b
      · subst u
        have hEq :
            (∑ v : V, if (b = a ∧ v = b) ∨ (b = b ∧ v = a) then 0 else g b v) =
              ∑ v : V, if v = a then 0 else g b v := by
          apply sum_congr rfl
          intro v hv
          by_cases hva : v = a <;> simp [hva,hab,hab.symm]
        rw [hEq,sum_remove]
        simp [hab,hab.symm]
      · simp [hua,hub,Ne.symm hua,Ne.symm hub]
  calc
    _ = ∑ u : V, ((∑ v : V, g u v) - (if a = u then g a b else 0) -
        (if b = u then g b a else 0)) := sum_congr rfl fun u _ => hrow u
    _ = _ := by rw [sum_sub_distrib,sum_sub_distrib]; simp

private theorem two_point_weight (w : V → ℝ) {a b : V} (hab : a ≠ b) :
    (∑ v : V, if v = a ∨ v = b then w v else 0) = w a + w b := by
  calc
    _ = ∑ v : V, ((if a = v then w a else 0) + (if b = v then w b else 0)) := by
      apply sum_congr rfl
      intro v hv
      by_cases hva : v = a
      · subst v
        simp [hab,hab.symm]
      · by_cases hvb : v = b
        · subst v
          simp [hab,hab.symm]
        · have hav : a ≠ v := Ne.symm hva
          have hbv : b ≠ v := Ne.symm hvb
          simp [hva,hvb,hav,hbv]
    _ = _ := by simp [sum_add_distrib]

theorem objective_matrix {δ : ℝ}
    {a b : V} (hab : a ≠ b) (c : V → V → ℝ) (c' : Option V → Option V → ℝ)
    (hcOld : ∀ u v, c' (some u) (some v) = c u v)
    (hcSymm : ∀ u v, c' u v = c' v u)
    (hcPath : c' none (some a) + c' none (some b) = c a b + δ)
    (x : V → V → ℝ) (hxab : x a b = 1) (hxba : x b a = 1) :
    objective c' (SubdivideSA.matrix a b x) = objective c x + δ := by
  unfold objective
  simp_rw [Fintype.sum_option]
  simp only [SubdivideSA.matrix,zero_mul,zero_add]
  have hold :
      (∑ u : V, ∑ v : V,
        c' (some u) (some v) *
          (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 0 else x u v)) =
        (∑ u : V, ∑ v : V, c u v * x u v) - c a b * x a b - c b a * x b a := by
    rw [← double_sum_remove_pair (fun u v => c u v * x u v) hab]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    rw [hcOld]
    split <;> simp_all
  have hnone :
      (∑ v : V, c' none (some v) * (if v = a ∨ v = b then 1 else 0)) =
        c' none (some a) + c' none (some b) := by
    simpa using two_point_weight (fun v => c' none (some v)) hab
  have hsome :
      (∑ u : V, c' (some u) none * (if u = a ∨ u = b then 1 else 0)) =
        c' none (some a) + c' none (some b) := by
    calc
      _ = ∑ u : V, c' none (some u) * (if u = a ∨ u = b then 1 else 0) := by
        apply sum_congr rfl
        intro u hu
        rw [hcSymm]
      _ = _ := hnone
  rw [sum_add_distrib,hnone,hsome,hold,hcPath]
  have hcba : c b a = c a b := by
    calc c b a = c' (some b) (some a) := (hcOld b a).symm
      _ = c' (some a) (some b) := hcSymm _ _
      _ = c a b := hcOld a b
  rw [hcba]
  rw [hxab,hxba]
  ring

private theorem objective_step {h z : ℕ} {i : Fin 3}
    {lane : V → Fin 3} {pos : V → ℕ} {a b : V}
    (hla : lane a = i) (hlb : lane b = i)
    (hpa : pos a = z) (hpb : pos b = h) (hz : z + 1 ≤ h)
    (x : V → V → ℝ) (hxab : x a b = 1) (hxba : x b a = 1) :
    objective (ThetaMetric.dist h (addLane i lane) (addPos z pos))
        (SubdivideSA.matrix a b x) =
      objective (ThetaMetric.dist h lane pos) x := by
  have hab : a ≠ b := by
    intro hab
    subst b
    omega
  refine (objective_matrix (δ := 0) hab _ _ ?_ ?_ ?_ x hxab hxba).trans (add_zero _)
  · intro u v
    rfl
  · exact ThetaMetric.dist_symm _ _ _
  · simp [ThetaMetric.dist,addLane,addPos,hla,hlb,hpa,hpb]
    have hzh : z ≤ h := by omega
    rw [Nat.dist_eq_sub_of_le hz,Nat.dist_eq_sub_of_le hzh]
    have hn : Nat.dist (z + 1) z + (h - (z + 1)) = h - z := by
      rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : z ≤ z + 1)]
      omega
    exact_mod_cast hn

private theorem graph_objective_step {h z : ℕ} {i : Fin 3}
    {lane : V → Fin 3} {pos : V → ℕ} {a b : V}
    (hla : lane a = i) (hlb : lane b = i)
    (hpa : pos a = z) (hpb : pos b = h) (hz : z + 1 < h)
    (x : V → V → ℝ) (hxab : x a b = 1) (hxba : x b a = 1) :
    objective (graphDist h (addLane i lane) (addPos z pos))
        (SubdivideSA.matrix a b x) =
      objective (graphDist h lane pos) x := by
  have hab : a ≠ b := by
    intro hab
    subst b
    omega
  refine (objective_matrix (δ := 0) hab _ _ ?_ ?_ ?_ x hxab hxba).trans (add_zero _)
  · intro u v
    simp [graphDist,addLane,addPos,ThetaMetric.dist]
  · intro u v
    unfold graphDist
    by_cases huv : u = v
    · subst v
      simp
    · rw [if_neg huv,if_neg (Ne.symm huv),ThetaMetric.dist_symm]
  · rw [add_zero]
    have hzh : z ≤ h := by omega
    have hnext : z + 1 ≤ h := by omega
    have hdistOld : ThetaMetric.dist h lane pos a b = (h - z : ℕ) := by
      simp [ThetaMetric.dist,hla,hlb,hpa,hpb,Nat.dist_eq_sub_of_le hzh]
    have hdistA :
        ThetaMetric.dist h (addLane i lane) (addPos z pos) none (some a) = 1 := by
      simp [ThetaMetric.dist,addLane,addPos,hla,hpa]
      rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : z ≤ z + 1)]
      omega
    have hdistB :
        ThetaMetric.dist h (addLane i lane) (addPos z pos) none (some b) =
          (h - (z + 1) : ℕ) := by
      simp [ThetaMetric.dist,addLane,addPos,hlb,hpb,Nat.dist_eq_sub_of_le hnext]
    rw [graphDist,graphDist,graphDist]
    simp only [Option.noConfusion,if_false,hab]
    rw [hdistA,hdistB,hdistOld]
    norm_num
    have htail : 1 ≤ h - (z + 1) := by omega
    have hwhole : 1 ≤ h - z := by omega
    rw [max_eq_right (by exact_mod_cast htail),max_eq_right (by exact_mod_cast hwhole)]
    exact_mod_cast (show 1 + (h - (z + 1)) = h - z by omega)

private def total (z : Fin 3 → ℕ) : ℕ := ∑ i, z i

private structure State (V₀ : Type u) [Fintype V₀] [DecidableEq V₀]
    (h d : ℕ) (sos : Bool) (lane₀ : V₀ → Fin 3) (pos₀ : V₀ → ℕ)
    (m₀ : Finset (V₀ × V₀) → ℝ) where
  W : Type u
  fintypeW : Fintype W
  decEqW : DecidableEq W
  lane : W → Fin 3
  pos : W → ℕ
  z : Fin 3 → ℕ
  a : Fin 3 → W
  b : Fin 3 → W
  M : Finset (W × W) → ℝ
  certified : Certified sos d M
  squares : ∀ t, SubtourSquares.SubtourSOS t m₀ → SubtourSquares.SubtourSOS t M
  positive : sos = true → 1 ≤ d
  bound : ∀ v, pos v ≤ h
  zbound : ∀ i, z i < h
  a_data : ∀ i, lane (a i) = i ∧ pos (a i) = z i
  b_data : ∀ i, lane (b i) = i ∧ pos (b i) = h
  forced : ∀ i, Forced sos d M (a i,b i)
  forcedRev : ∀ i, Forced sos d M (b i,a i)
  covered : ∀ i j, j ≤ z i → ∃ v, lane v = i ∧ pos v = j
  objective_eq : objective (ThetaMetric.dist h lane pos) (fun u v => M {(u,v)}) =
    objective (ThetaMetric.dist h lane₀ pos₀) (fun u v => m₀ {(u,v)})
  graphObjective_eq : objective (graphDist h lane pos) (fun u v => M {(u,v)}) =
    objective (graphDist h lane₀ pos₀) (fun u v => m₀ {(u,v)})
  boundary_eq : ∀ q : ℕ → Prop, ∀ [DecidablePred q], (∀ j, 0 < j → j < h → ¬q j) →
    (univ.filter fun v => q (pos v)).card = (univ.filter fun v => q (pos₀ v)).card
  interiorUnique : (∀ v, pos₀ v = 0 ∨ pos₀ v = h) → InteriorUnique h lane pos
  frontier : (∀ v, pos₀ v = 0 ∨ pos₀ v = h) →
    ∀ v, 0 < pos v → z (lane v) < pos v → pos v = h
  laneTwoBoundary : (∀ v, pos₀ v = 0 ∨ pos₀ v = h) → z 2 = 0 →
    ∀ v, lane v = 2 → pos v = 0 ∨ pos v = h
  card_eq : Fintype.card W = Fintype.card V₀ + total z

private noncomputable def State.step
    {V₀ : Type u} [Fintype V₀] [DecidableEq V₀]
    {h d : ℕ} {sos : Bool} {lane₀ : V₀ → Fin 3} {pos₀ : V₀ → ℕ}
    {m₀ : Finset (V₀ × V₀) → ℝ}
    (s : State V₀ h d sos lane₀ pos₀ m₀) (i : Fin 3)
    (hi : s.z i + 1 < h) : State V₀ h d sos lane₀ pos₀ m₀ := by
  letI : Fintype s.W := s.fintypeW
  letI : DecidableEq s.W := s.decEqW
  have hab : s.a i ≠ s.b i := by
    intro hab
    have ha := (s.a_data i).2
    have hb := (s.b_data i).2
    rw [hab,hb] at ha
    omega

  have hbad (j : Fin 3) (hji : j ≠ i) :
      ¬((s.a j = s.a i ∧ s.b j = s.b i) ∨
        (s.a j = s.b i ∧ s.b j = s.a i)) := by
    rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · have h := congrArg s.lane ha
      rw [(s.a_data j).1,(s.a_data i).1] at h
      exact hji h
    · have h := congrArg s.lane ha
      rw [(s.a_data j).1,(s.b_data i).1] at h
      exact hji h
  have hbadRev (j : Fin 3) (hji : j ≠ i) :
      ¬((s.b j = s.a i ∧ s.a j = s.b i) ∨
        (s.b j = s.b i ∧ s.a j = s.a i)) := by
    simpa [and_comm,or_comm] using hbad j hji
  let a' : Fin 3 → Option s.W := fun j => if j = i then none else some (s.a j)
  let b' : Fin 3 → Option s.W := fun j => some (s.b j)
  have hex : ∃ M : Finset (Option s.W × Option s.W) → ℝ,
      Certified sos d M ∧
      (fun u v => M {(u,v)}) =
        SubdivideSA.matrix (s.a i) (s.b i) (fun u v => s.M {(u,v)}) ∧
      (∀ j, Forced sos d M (a' j,b' j)) ∧
      (∀ j, Forced sos d M (b' j,a' j)) ∧
      (∀ t, SubtourSquares.SubtourSOS t s.M → SubtourSquares.SubtourSOS t M) := by
    by_cases hs : sos = true
    ·
        have hcert : SubtourSquares.SubtourSOS d s.M := by
          simpa [Certified,hs] using s.certified
        have hforce : SubdivideSOS.Fixed d s.M (s.a i,s.b i) := by
          simpa [Forced,hs] using s.forced i
        have hforceRev : SubdivideSOS.Fixed d s.M (s.b i,s.a i) := by
          simpa [Forced,hs] using s.forcedRev i
        have hd : 1 ≤ d := s.positive hs
        obtain ⟨M,hM,hproj,hsa,has,hsb,hbs,htransport,hdet⟩ :=
          SubdivideSOS.exists_subdivision hd hcert hab hforce hforceRev
        have hone : s.M {(s.a i,s.b i)} = 1 :=
          (hforce ∅ (by simp)).trans hcert.norm
        refine ⟨M,by simpa [Certified,hs] using hM,hproj,?_,?_,?_⟩
        · intro j
          by_cases hji : j = i
          · subst j
            simpa [Forced,hs,a',b'] using hbs
          · have hold : SubdivideSOS.Fixed d s.M (s.a j,s.b j) := by
              simpa [Forced,hs] using s.forced j
            have himage : SubdivideSA.arcImage (s.a i) (s.b i)
                (some (s.a j),some (s.b j)) = .old (s.a j,s.b j) := by
              simp [SubdivideSA.arcImage,hbad j hji]
            simpa [Forced,hs,a',b',hji] using htransport _ _ himage hold
        · intro j
          by_cases hji : j = i
          · subst j
            simpa [Forced,hs,a',b'] using hsb
          · have hold : SubdivideSOS.Fixed d s.M (s.b j,s.a j) := by
              simpa [Forced,hs] using s.forcedRev j
            have himage : SubdivideSA.arcImage (s.a i) (s.b i)
                (some (s.b j),some (s.a j)) = .old (s.b j,s.a j) := by
              simp [SubdivideSA.arcImage,hbadRev j hji]
            simpa [Forced,hs,a',b',hji] using htransport _ _ himage hold
        · intro t ht
          rw [hdet]
          exact SubdivideSOS.subtourSOS_moment ht hab (SubdivideSOS.fixed_of_one ht hone)
    · have hs0 : sos = false := Bool.eq_false_of_not_eq_true hs
      have hcert : Signed d s.M := by
        simpa [Certified,hs0] using s.certified
      have hforce : s.M {(s.a i,s.b i)} = 1 := by
        simpa [Forced,hs0] using s.forced i
      obtain ⟨M,hM,hproj,hdet⟩ := SubdivideSA.exists_subdivision hcert hab hforce
      refine ⟨M,by simpa [Certified,hs0] using hM,hproj,?_,?_,?_⟩
      · intro j
        by_cases hji : j = i
        · subst j
          simpa [Forced,hs0,a',b',SubdivideSA.matrix] using
            congrFun (congrFun hproj none) (some (s.b i))
        · have hj : s.M {(s.a j,s.b j)} = 1 := by
            simpa [Forced,hs0] using s.forced j
          simpa [Forced,hs0,a',b',hji,SubdivideSA.matrix,hbad j hji,hj] using
            congrFun (congrFun hproj (some (s.a j))) (some (s.b j))
      · intro j
        by_cases hji : j = i
        · subst j
          simpa [Forced,hs0,a',b',SubdivideSA.matrix] using
            congrFun (congrFun hproj (some (s.b i))) none
        · have hj : s.M {(s.b j,s.a j)} = 1 := by
            simpa [Forced,hs0] using s.forcedRev j
          simpa [Forced,hs0,a',b',hji,SubdivideSA.matrix,hbadRev j hji,hj] using
            congrFun (congrFun hproj (some (s.b j))) (some (s.a j))
      · intro t ht
        rw [hdet]
        exact SubdivideSOS.subtourSOS_moment ht hab (SubdivideSOS.fixed_of_one ht hforce)
  let M := Classical.choose hex
  have hM := (Classical.choose_spec hex).1
  have hproj := (Classical.choose_spec hex).2.1
  have hforced := (Classical.choose_spec hex).2.2.1
  have hforcedRev := (Classical.choose_spec hex).2.2.2.1
  have hsquares := (Classical.choose_spec hex).2.2.2.2
  let z' : Fin 3 → ℕ := Function.update s.z i (s.z i + 1)
  let lane' := addLane i s.lane
  let pos' := addPos (s.z i) s.pos
  have hprojAt (u v : Option s.W) :
      M {(u,v)} = SubdivideSA.matrix (s.a i) (s.b i)
        (fun x y => s.M {(x,y)}) u v := congrFun (congrFun hproj u) v
  have hnorm : s.M ∅ = 1 := by
    by_cases hs : sos = true
    · have hc : SubtourSquares.SubtourSOS d s.M := by
        simpa [Certified,hs] using s.certified
      exact hc.norm
    · have hs0 : sos = false := Bool.eq_false_of_not_eq_true hs
      have hc : Signed d s.M := by
        simpa [Certified,hs0] using s.certified
      exact hc.normalized
  have hvalue : s.M {(s.a i,s.b i)} = 1 := by
    by_cases hs : sos = true
    · have hf : SubdivideSOS.Fixed d s.M (s.a i,s.b i) := by
        simpa [Forced,hs] using s.forced i
      exact (hf ∅ (by simp)).trans hnorm
    · have hs0 : sos = false := Bool.eq_false_of_not_eq_true hs
      simpa [Forced,hs0] using s.forced i
  have hvalueRev : s.M {(s.b i,s.a i)} = 1 := by
    by_cases hs : sos = true
    · have hf : SubdivideSOS.Fixed d s.M (s.b i,s.a i) := by
        simpa [Forced,hs] using s.forcedRev i
      exact (hf ∅ (by simp)).trans hnorm
    · have hs0 : sos = false := Bool.eq_false_of_not_eq_true hs
      simpa [Forced,hs0] using s.forcedRev i
  refine {
    W := Option s.W
    fintypeW := inferInstance
    decEqW := inferInstance
    lane := lane'
    pos := pos'
    z := z'
    a := a'
    b := b'
    M := M
    certified := hM
    squares := fun t hm => hsquares t (s.squares t hm)
    positive := s.positive
    bound := ?_
    zbound := ?_
    a_data := ?_
    b_data := ?_
    forced := hforced
    forcedRev := hforcedRev
    covered := ?_
    objective_eq := ?_
    graphObjective_eq := ?_
    boundary_eq := ?_
    interiorUnique := ?_
    frontier := ?_
    laneTwoBoundary := ?_
    card_eq := ?_ }
  · intro v
    cases v with
    | none => exact Nat.le_of_lt hi
    | some v => exact s.bound v
  · intro j
    by_cases hji : j = i
    · subst j
      simp [z',hi]
    · simpa [z',Function.update_of_ne hji] using s.zbound j
  · intro j
    by_cases hji : j = i
    · subst j
      simp [a',lane',pos',z',addLane,addPos]
    · simpa [a',lane',pos',z',hji,addLane,addPos] using s.a_data j
  · intro j
    simpa [b',lane',pos',addLane,addPos] using s.b_data j
  · intro j k hk
    by_cases hji : j = i
    · subst j
      simp only [z',Function.update_self] at hk
      by_cases htop : k = s.z i + 1
      · subst k
        exact ⟨none,rfl,rfl⟩
      · have hkold : k ≤ s.z i := by omega
        obtain ⟨v,hvLane,hvPos⟩ := s.covered i k hkold
        exact ⟨some v,hvLane,hvPos⟩
    · have hkold : k ≤ s.z j := by simpa [z',Function.update_of_ne hji] using hk
      obtain ⟨v,hvLane,hvPos⟩ := s.covered j k hkold
      exact ⟨some v,hvLane,hvPos⟩
  · rw [show (fun u v => M {(u,v)}) =
        SubdivideSA.matrix (s.a i) (s.b i) (fun u v => s.M {(u,v)}) from hproj]
    rw [objective_step (s.a_data i).1 (s.b_data i).1
      (s.a_data i).2 (s.b_data i).2 (Nat.le_of_lt hi)]
    · exact s.objective_eq
    · exact hvalue
    · exact hvalueRev
  · rw [show (fun u v => M {(u,v)}) =
        SubdivideSA.matrix (s.a i) (s.b i) (fun u v => s.M {(u,v)}) from hproj]
    rw [graph_objective_step (s.a_data i).1 (s.b_data i).1
      (s.a_data i).2 (s.b_data i).2 hi]
    · exact s.graphObjective_eq
    · exact hvalue
    · exact hvalueRev
  · intro q inst hq
    refine Eq.trans ?_ (s.boundary_eq q hq)
    simp only [card_filter,Fintype.sum_option,pos',addPos,hq _ (Nat.succ_pos _) hi,
      ↓reduceIte,zero_add,add_zero]
  · intro hbase
    unfold InteriorUnique
    intro u v hu huint hlane hpos
    cases u with
    | none =>
        cases v with
        | none => rfl
        | some v =>
            exfalso
            have hvlane : s.lane v = i := by
              simpa [lane',addLane] using hlane.symm
            have hvpos : s.pos v = s.z i + 1 := by
              simpa [pos',addPos] using hpos.symm
            have hvfront : s.pos v = h := by
              apply s.frontier hbase v
              · omega
              · rw [hvlane,hvpos]
                omega
            omega
    | some u =>
        cases v with
        | none =>
            exfalso
            have hulane : s.lane u = i := by
              simpa [lane',addLane] using hlane
            have hupos : s.pos u = s.z i + 1 := by
              simpa [pos',addPos] using hpos
            have hufront : s.pos u = h := by
              apply s.frontier hbase u
              · omega
              · rw [hulane,hupos]
                omega
            omega
        | some v =>
            apply congrArg some
            apply s.interiorUnique hbase u v
            · simpa [pos',addPos] using hu
            · simpa [pos',addPos] using huint
            · simpa [lane',addLane] using hlane
            · simpa [pos',addPos] using hpos
  · intro hbase v hv hzv
    cases v with
    | none =>
        simp [lane',pos',z',addLane,addPos] at hzv
    | some v =>
        apply s.frontier hbase v
        · simpa [pos',addPos] using hv
        · have hle : s.z (s.lane v) ≤ z' (s.lane v) := by
            by_cases hvi : s.lane v = i
            · simp [z',hvi]
            · simp [z',Function.update_of_ne hvi]
          apply lt_of_le_of_lt hle
          simpa [lane',pos',addLane,addPos] using hzv
  · intro hbase hzTwo v hvLane
    have hne : i ≠ 2 := by
      intro hiTwo
      subst i
      simp [z'] at hzTwo
    cases v with
    | none =>
        simp [lane',addLane] at hvLane
        exact (hne hvLane).elim
    | some v =>
        apply s.laneTwoBoundary hbase
        · simpa [z',Function.update_of_ne (Ne.symm hne)] using hzTwo
        · simpa [lane',addLane] using hvLane
  · rw [Fintype.card_option,s.card_eq]
    have htotal : total z' = total s.z + 1 := by
      unfold total z'
      rw [Finset.sum_update_of_mem (mem_univ i)]
      have herase : (univ : Finset (Fin 3)) \ {i} = univ.erase i := by
        ext j
        simp [and_comm]
      rw [herase]
      rw [← sum_erase_add univ s.z (mem_univ i)]
      omega
    omega

private theorem State.step_z_self
    {V₀ : Type u} [Fintype V₀] [DecidableEq V₀]
    {h d : ℕ} {sos : Bool} {lane₀ : V₀ → Fin 3} {pos₀ : V₀ → ℕ}
    {m₀ : Finset (V₀ × V₀) → ℝ}
    (s : State V₀ h d sos lane₀ pos₀ m₀) (i : Fin 3)
    (hi : s.z i + 1 < h) : (s.step i hi).z i = s.z i + 1 := by
  simp [State.step]

private theorem State.step_z_of_ne
    {V₀ : Type u} [Fintype V₀] [DecidableEq V₀]
    {h d : ℕ} {sos : Bool} {lane₀ : V₀ → Fin 3} {pos₀ : V₀ → ℕ}
    {m₀ : Finset (V₀ × V₀) → ℝ}
    (s : State V₀ h d sos lane₀ pos₀ m₀) (i j : Fin 3)
    (hi : s.z i + 1 < h) (hji : j ≠ i) :
    (s.step i hi).z j = s.z j := by
  simp [State.step,hji]

private structure AdvanceResult
    {V₀ : Type u} [Fintype V₀] [DecidableEq V₀]
    {h d : ℕ} {sos : Bool} {lane₀ : V₀ → Fin 3} {pos₀ : V₀ → ℕ}
    {m₀ : Finset (V₀ × V₀) → ℝ}
    (s : State V₀ h d sos lane₀ pos₀ m₀) (i : Fin 3) (n : ℕ) where
  state : State V₀ h d sos lane₀ pos₀ m₀
  z_self : state.z i = s.z i + n
  z_other : ∀ j, j ≠ i → state.z j = s.z j

private noncomputable def advance
    {V₀ : Type u} [Fintype V₀] [DecidableEq V₀]
    {h d : ℕ} {sos : Bool} {lane₀ : V₀ → Fin 3} {pos₀ : V₀ → ℕ}
    {m₀ : Finset (V₀ × V₀) → ℝ}
    (s : State V₀ h d sos lane₀ pos₀ m₀) (i : Fin 3) (n : ℕ)
    (hn : s.z i + n < h) : AdvanceResult s i n := by
  match n with
  | 0 => exact ⟨s,by simp,fun _ _ => rfl⟩
  | n + 1 =>
      have hstep : s.z i + 1 < h := by omega
      let s' := s.step i hstep
      have hz' : s'.z i = s.z i + 1 := s.step_z_self i hstep
      have hn' : s'.z i + n < h := by omega
      let r := advance s' i n hn'
      refine ⟨r.state,?_,?_⟩
      · rw [r.z_self,hz']
        omega
      · intro j hji
        rw [r.z_other j hji]
        exact s.step_z_of_ne i j hstep hji
termination_by n
decreasing_by omega

theorem exists_stretched_core
    {h d : ℕ} {sos : Bool} (third : Bool) (hh : 2 ≤ h)
    (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) (a b : Fin 3 → V)
    (hend : ∀ i, lane (a i) = i ∧ lane (b i) = i ∧
      pos (a i) = 0 ∧ pos (b i) = h)
    {m : Finset (V × V) → ℝ} (hm : Certified sos d m)
    (hpositive : sos = true → 1 ≤ d)
    (hforced : ∀ i, Forced sos d m (a i,b i))
    (hforcedRev : ∀ i, Forced sos d m (b i,a i)) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W)
      (l : W → Fin 3) (p : W → ℕ) (M : Finset (W × W) → ℝ)
      (A B : Fin 3 → W),
      Certified sos d M ∧
      (∀ i, l (A i) = i ∧ p (A i) =
        (if i = 2 then (if third then h - 1 else 0) else h - 1)) ∧
      (∀ i, l (B i) = i ∧ p (B i) = h) ∧
      (∀ i, Forced sos d M (A i,B i)) ∧
      (∀ i, Forced sos d M (B i,A i)) ∧
      (∀ v, p v ≤ h) ∧
      (∀ i : Fin 3, i ≠ 2 ∨ third = true →
        ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j) ∧
      objective (ThetaMetric.dist h l p) (fun u v => M {(u,v)}) =
        objective (ThetaMetric.dist h lane pos) (fun u v => m {(u,v)}) ∧
      objective (graphDist h l p) (fun u v => M {(u,v)}) =
        objective (graphDist h lane pos) (fun u v => m {(u,v)}) ∧
      boundaryCount h p = boundaryCount h pos ∧
      ((∀ v, pos v = 0 ∨ pos v = h) → InteriorUnique h l p) ∧
      (third = false → (∀ v, pos v = 0 ∨ pos v = h) →
        ∀ v, l v = 2 → p v = 0 ∨ p v = h) ∧
      Fintype.card W = Fintype.card V +
        (2 + if third then 1 else 0) * (h - 1) ∧
      (∀ t, SubtourSquares.SubtourSOS t m → SubtourSquares.SubtourSOS t M) ∧
      (univ.filter fun v => p v = h).card = (univ.filter fun v => pos v = h).card := by
  let s0 : State V h d sos lane pos m := {
    W := V
    fintypeW := inferInstance
    decEqW := inferInstance
    lane := lane
    pos := pos
    z := fun _ => 0
    a := a
    b := b
    M := m
    certified := hm
    squares := fun _ h => h
    positive := hpositive
    bound := hpos
    zbound := fun _ => by omega
    a_data := fun i => ⟨(hend i).1,(hend i).2.2.1⟩
    b_data := fun i => ⟨(hend i).2.1,(hend i).2.2.2⟩
    forced := hforced
    forcedRev := hforcedRev
    covered := fun i j hj => by
      have hj0 : j = 0 := by omega
      subst j
      exact ⟨a i,(hend i).1,(hend i).2.2.1⟩
    objective_eq := rfl
    graphObjective_eq := rfl
    boundary_eq := fun _ _ _ => rfl
    interiorUnique := fun hbase => by
      unfold InteriorUnique
      intro u v hu huint hlane huv
      rcases hbase u with hu0 | huh
      · omega
      · omega
    frontier := fun hbase v hv hzv => by
      rcases hbase v with hv0 | hvh
      · omega
      · exact hvh
    laneTwoBoundary := fun hbase hz v hv => hbase v
    card_eq := by simp [total] }
  let n := h - 1
  have hn0 : s0.z (0 : Fin 3) + n < h := by simp [s0,n]; omega
  let r0 := advance s0 (0 : Fin 3) n hn0
  let s1 := r0.state
  have hs1one : s1.z (1 : Fin 3) = 0 := by
    exact r0.z_other 1 (by decide)
  have hn1 : s1.z (1 : Fin 3) + n < h := by rw [hs1one]; dsimp only [n]; omega
  let r1 := advance s1 (1 : Fin 3) n hn1
  let s2 := r1.state
  have hs2two : s2.z (2 : Fin 3) = 0 := by
    rw [r1.z_other 2 (by decide)]
    exact r0.z_other 2 (by decide)
  let n2 := if third then n else 0
  have hn2 : s2.z (2 : Fin 3) + n2 < h := by
    rw [hs2two]
    cases third <;> simp [n2,n] <;> omega
  let r2 := advance s2 (2 : Fin 3) n2 hn2
  let s3 := r2.state
  have hz0 : s3.z (0 : Fin 3) = h - 1 := by
    change r2.state.z (0 : Fin 3) = h - 1
    rw [r2.z_other 0 (by decide),r1.z_other 0 (by decide),r0.z_self]
    simp [s0,n]
  have hz1 : s3.z (1 : Fin 3) = h - 1 := by
    change r2.state.z (1 : Fin 3) = h - 1
    rw [r2.z_other 1 (by decide),r1.z_self,hs1one]
    simp [n]
  have hz2 : s3.z (2 : Fin 3) = n2 := by
    change r2.state.z (2 : Fin 3) = n2
    rw [r2.z_self,hs2two]
    simp
  letI : Fintype s3.W := s3.fintypeW
  letI : DecidableEq s3.W := s3.decEqW
  refine ⟨s3.W,inferInstance,inferInstance,s3.lane,s3.pos,s3.M,s3.a,s3.b,
    s3.certified,?_,s3.b_data,s3.forced,s3.forcedRev,s3.bound,?_,
    s3.objective_eq,s3.graphObjective_eq,
    s3.boundary_eq (fun j => j = 0 ∨ j = h) (by intros; omega),s3.interiorUnique,?_,?_,s3.squares,
    s3.boundary_eq (fun j => j = h) (by intros; omega)⟩
  · intro i
    refine ⟨(s3.a_data i).1,?_⟩
    rw [(s3.a_data i).2]
    fin_cases i
    · simp [hz0]
    · simp [hz1]
    · simp [hz2,n2]
      cases third <;> simp [n]
  · intro i hiCover j hj
    by_cases hjh : j = h
    · subst j
      exact ⟨s3.b i,(s3.b_data i).1,(s3.b_data i).2⟩
    · have hjz : j ≤ s3.z i := by
        fin_cases i
        · change j ≤ s3.z 0
          rw [hz0]
          omega
        · change j ≤ s3.z 1
          rw [hz1]
          omega
        · rcases hiCover with hne | hthird
          · exact (hne rfl).elim
          · simp [hz2,n2,hthird,n]
            omega
      exact s3.covered i j hjz
  · intro hthird hbase v hv
    apply s3.laneTwoBoundary hbase
    · rw [hz2]
      simp [n2,hthird]
    · exact hv
  · have htotal : total s3.z =
        (2 + if third then 1 else 0) * (h - 1) := by
      unfold total
      rw [Fin.sum_univ_three]
      rw [hz0,hz1,hz2]
      simp [n2,n]
      cases third <;> simp <;> omega
    exact s3.card_eq.trans (congrArg (Fintype.card V + ·) htotal)

/-- Subdivision stretches forced hub edges across all three rails. -/
theorem exists_stretched
    {h t : ℕ} (hh : 2 ≤ h) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) (a b : Fin 3 → V)
    (hend : ∀ i, lane (a i) = i ∧ lane (b i) = i ∧
      pos (a i) = 0 ∧ pos (b i) = h)
    {m : Finset (V × V) → ℝ} (hm : Signed t m)
    (hforced : ∀ i, m {(a i,b i)} = 1) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W)
      (l : W → Fin 3) (p : W → ℕ) (M : Finset (W × W) → ℝ),
      Signed t M ∧
      (∀ v, p v ≤ h) ∧
      (∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j) ∧
      objective (ThetaMetric.dist h l p) (fun u v => M {(u,v)}) =
        objective (ThetaMetric.dist h lane pos) (fun u v => m {(u,v)}) ∧
      Fintype.card W = Fintype.card V + 3 * (h - 1) := by
  have hrev : ∀ i, m {(b i,a i)} = 1 := by
    intro i
    exact (hm.base.symm (b i) (a i)).trans (hforced i)
  obtain ⟨W,iW,dW,l,p,M,A,B,hM,_hA,_hB,_hforced,_hforcedRev,hp,hcover,
      hobj,hgraph,_hboundary,_hunique,
      _hlaneTwo,hcard,_hsquares,_hright⟩ :=
    exists_stretched_core (sos := false) true hh lane pos hpos a b hend hm
      (by simp) hforced hrev
  refine ⟨W,iW,dW,l,p,M,hM,hp,?_,hobj,hcard⟩
  intro i j hj
  exact hcover i (Or.inr rfl) j hj

/-- Ordered subtour squares also survive the three rail stretch. -/
theorem exists_stretched_sos
    {h d : ℕ} (hh : 2 ≤ h) (hd : 1 ≤ d)
    (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) (hbase : ∀ v, pos v = 0 ∨ pos v = h)
    (a b : Fin 3 → V)
    (hend : ∀ i, lane (a i) = i ∧ lane (b i) = i ∧
      pos (a i) = 0 ∧ pos (b i) = h)
    {m : Finset (V × V) → ℝ} (hm : SubtourSquares.SubtourSOS d m)
    (hforced : ∀ i, SubdivideSOS.Fixed d m (a i,b i))
    (hforcedRev : ∀ i, SubdivideSOS.Fixed d m (b i,a i)) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W)
      (l : W → Fin 3) (p : W → ℕ) (M : Finset (W × W) → ℝ),
      SubtourSquares.SubtourSOS d M ∧
      (∀ v, p v ≤ h) ∧
      (∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j) ∧
      objective (ThetaMetric.dist h l p) (fun u v => M {(u,v)}) =
        objective (ThetaMetric.dist h lane pos) (fun u v => m {(u,v)}) ∧
      objective (graphDist h l p) (fun u v => M {(u,v)}) =
        objective (graphDist h lane pos) (fun u v => m {(u,v)}) ∧
      boundaryCount h p = Fintype.card V ∧
      InteriorUnique h l p ∧
      Fintype.card W = Fintype.card V + 3 * (h - 1) := by
  obtain ⟨W,iW,dW,l,p,M,A,B,hM,_hA,_hB,_hforcedOut,_hforcedRevOut,hp,
      hcover,hobj,hgraph,hboundary,hunique,
      _hlaneTwo,hcard,_hsquares,_hright⟩ :=
    exists_stretched_core (sos := true) true hh lane pos hpos a b hend hm
      (by simpa using hd) hforced hforcedRev
  have hbaseCount : boundaryCount h pos = Fintype.card V := by
    simp [boundaryCount,hbase]
  refine ⟨W,iW,dW,l,p,M,hM,hp,?_,hobj,hgraph,
    hboundary.trans hbaseCount,hunique hbase,hcard⟩
  intro i j hj
  exact hcover i (Or.inr rfl) j hj

/-- Subdivision stretches two rail edges and keeps the third edge fixed. -/
theorem exists_stretched_two_sos
    {h d : ℕ} (hh : 2 ≤ h) (hd : 1 ≤ d)
    (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) (hbase : ∀ v, pos v = 0 ∨ pos v = h)
    (a b : Fin 3 → V)
    (hend : ∀ i, lane (a i) = i ∧ lane (b i) = i ∧
      pos (a i) = 0 ∧ pos (b i) = h)
    {m : Finset (V × V) → ℝ} (hm : SubtourSquares.SubtourSOS d m)
    (hforced : ∀ i, SubdivideSOS.Fixed d m (a i,b i))
    (hforcedRev : ∀ i, SubdivideSOS.Fixed d m (b i,a i)) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W)
      (l : W → Fin 3) (p : W → ℕ) (M : Finset (W × W) → ℝ)
      (s t : W),
      SubtourSquares.SubtourSOS d M ∧
      (∀ v, p v ≤ h) ∧
      (∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h →
        ∃ v, l v = i ∧ p v = j) ∧
      l s = 2 ∧ p s = 0 ∧ l t = 2 ∧ p t = h ∧
      SubdivideSOS.Fixed d M (s,t) ∧ SubdivideSOS.Fixed d M (t,s) ∧
      (∀ v, l v = 2 → p v = 0 ∨ p v = h) ∧
      InteriorUnique h l p ∧ boundaryCount h p = Fintype.card V ∧
      objective (ThetaMetric.dist h l p) (fun u v => M {(u,v)}) =
        objective (ThetaMetric.dist h lane pos) (fun u v => m {(u,v)}) ∧
      objective (graphDist h l p) (fun u v => M {(u,v)}) =
        objective (graphDist h lane pos) (fun u v => m {(u,v)}) ∧
      Fintype.card W = Fintype.card V + 2 * (h - 1) := by
  obtain ⟨W,iW,dW,l,p,M,A,B,hM,hA,hB,hforceOut,hforceRevOut,hp,hcover,
      hobj,hgraph,hboundary,hunique,hlineTwo,hcard,_hsquares,_hright⟩ :=
    exists_stretched_core (sos := true) false hh lane pos hpos a b hend hm
      (by simpa using hd) hforced hforcedRev
  have hbaseCount : boundaryCount h pos = Fintype.card V := by
    simp [boundaryCount,hbase]
  refine ⟨W,iW,dW,l,p,M,A 2,B 2,hM,hp,?_,(hA 2).1,?_,(hB 2).1,
    (hB 2).2,hforceOut 2,hforceRevOut 2,hlineTwo rfl hbase,
    hunique hbase,hboundary.trans hbaseCount,hobj,hgraph,?_⟩
  · intro i hi j hj
    exact hcover i (Or.inl hi) j hj
  · simpa using (hA 2).2
  · simpa using hcard

#print axioms exists_stretched
#print axioms exists_stretched_sos
#print axioms exists_stretched_two_sos
#print axioms exists_stretched_core

end

end StretchRails
