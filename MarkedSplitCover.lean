import PairBase
import IntegralLoads
import AverageRepair
import LineCore

/-!
# Equal weights for complementary colors and their repairs

Use a lower bound on separation for one specified pair at each vertex.
The rank estimate gives a strict upper bound on the use of each edge.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

/-- Replace real probabilities by a list of rows with the same upper quotas. -/
theorem quota_list {J U : Type} [Fintype J] [Fintype U] [DecidableEq U]
    (d : ℕ) (hd : 0 < d) (L : J → U → ℕ) (b : U → ℕ)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hv : ∀ u, (∑ j, p j * L j u) ≤ (b u : ℝ) / d) :
    ∃ q : ℕ, 0 < q ∧ ∃ f : Fin (d * q) → J, ∀ u, (∑ i, L (f i) u) ≤ q * b u := by
  apply uniform_load d hd L b
  intro w hw
  obtain ⟨j,hj⟩ := AverageRepair.exists_le_weighted_average
    (f := fun a => ∑ u, (L a u : ℝ) * w u) hp ht
  refine ⟨j,hj.trans ?_⟩
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_le_sum fun u _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hv u) (hw u)

variable {E V Ω : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype Ω] {g : E → V × V} {p : Ω → ℝ} {x : Ω → E → Bool}

private theorem rank_repairs (hg : Quartic g) (hr : ColorRank g p x) (hp : ∀ i, 0 ≤ p i) :
    ∃ (J : Type) (_ : Fintype J) (z : J → ℝ) (F : J → Ω × Bool → Finset E),
      (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      (∀ j i b, Connected g (color (x i) b ∪ F j (i,b))) ∧
      ∀ e, (∑ j, z j * Use (fun i => p i.1) (F j) e) ≤ (1 - 1 / (Fintype.card V : ℝ)) / 6 := by
  let S (i : Ω × Bool) := color (x i.1) i.2
  have hall : Connected g univ := by
    intro f hf u v
    by_contra hv
    have hc := hg.cuts f ⟨u,v,hv⟩
    have hz : boundary g f = 0 := sum_eq_zero fun e _ => by simp [jump,hf e (mem_univ e)]
    omega
  have hx : PartitionBounds (fun _ => g) S (fun i => p i.1)
      (fun _ => (1 - 1 / (Fintype.card V : ℝ)) / 6) := by
    apply RankBound.partition hr
    intro P f hf
    refine (mul_le_mul_of_nonneg_right (regular_partition_density (by decide) hg.cuts P f hf)
      (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun e _ => by push_cast; ring
  obtain ⟨J,hJ,z,F,hz,ht,hc,hb⟩ := (joint_rank_iff (fun _ => hall) (fun i : Ω × Bool => hp i.1)).mp hx
  exact ⟨J,hJ,z,F,hz,ht,fun j i b => hc j (i,b),hb⟩

/-- Use the same pairs of colors for all edge bounds and separation quotas. -/
theorem ColorRank.list (hr : ColorRank g p x) (hg : Quartic g)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∀ i, Parity g (x i))
    {A B : V → E} (hm : ∀ v, 2/3 ≤ sep p x (A v) (B v)) :
    let n := Fintype.card V
    ∃ q : ℕ, 0 < q ∧ ∃ (X : Fin (6*n*q) → E → Bool) (D : Fin (6*n*q) → Bool → Finset E),
      (∀ i, Parity g (X i)) ∧
      (∀ i b, Connected g (color (X i) b ∪ D i b)) ∧
      (∀ e, (∑ i, ∑ b, if e ∈ D i b then 1 else 0) ≤ q * (n-1)) ∧
      ∀ v, (∑ i, if X i (A v) = X i (B v) then 1 else 0) ≤ q * (2*n) := by
  intro n
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨J,hJ,z,F,hz,hz1,hc,hb⟩ := rank_repairs hg hr hp
  let w (a : J × Ω) := z a.1 * p a.2
  have hw (a) : 0 ≤ w a := mul_nonneg (hz a.1) (hp a.2)
  have hw1 : ∑ a, w a = 1 := by simp [w,Fintype.sum_prod_type,← mul_sum,ht,hz1]
  let L (a : J × Ω) : E ⊕ V → ℕ := Sum.elim
    (fun e => ∑ b, if e ∈ F a.1 (a.2,b) then 1 else 0)
    (fun v => if x a.2 (A v) = x a.2 (B v) then 1 else 0)
  let k : E ⊕ V → ℕ := Sum.elim (fun _ => n-1) (fun _ => 2*n)
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : ∀ u, (∑ a, w a * L a u) ≤ (k u : ℝ) / ↑(6*n) := by
    rintro (e|v)
    · have hh : ((k (.inl e) : ℕ) : ℝ) / ↑(6*n) = (1 - 1 / (Fintype.card V : ℝ)) / 6 := by
        simp only [k,Sum.elim_inl,Nat.cast_sub hn,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
        change _ = (1-1/(n:ℝ))/6
        field_simp
        exact Or.inl (mul_comm _ _)
      rw [hh]
      refine le_trans (le_of_eq ?_) (hb e)
      simp only [Fintype.sum_prod_type,Use,w,L,Sum.elim_inl,Nat.cast_sum,
        Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,mul_ite,mul_one,mul_zero]
    · have hh : ((k (.inr v) : ℕ) : ℝ) / ↑(6*n) = 1/3 := by
        simp only [k,Sum.elim_inr,Nat.cast_mul,Nat.cast_ofNat]
        field_simp
        ring
      rw [hh]
      have hsum : (∑ i, p i * (if x i (A v) = x i (B v) then (1:ℝ) else 0)) +
          sep p x (A v) (B v) = 1 := by
        refine Eq.trans ?_ ht
        rw [sep,rate,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by dsimp [diff]; split <;> ring
      simp only [Fintype.sum_prod_type,w,L,Sum.elim_inr,Nat.cast_ite,Nat.cast_one,
        Nat.cast_zero,mul_assoc,← mul_sum]
      rw [← sum_mul _ z (∑ i, p i * (if x i (A v) = x i (B v) then (1:ℝ) else 0)),hz1,one_mul]
      linarith [hm v]
  obtain ⟨q,hq,f,hf⟩ := quota_list (6*n) (by omega) L k w hw hw1 hu
  exact ⟨q,hq,fun i => x (f i).2,fun i b => F (f i).1 ((f i).2,b),
    fun i => hx _,fun i b => hc _ _ _,fun e => hf (.inl e),fun v => hf (.inr v)⟩

#print axioms ColorRank.list

end
end RailBridge.Paired

/-!
# Two walks from each complementary pair

Use one copy of an edge in its color. Add two copies for a repair only if the edge has the other color.
The odd incidence of a pair then depends only on its colors.
-/

namespace RailBridge.Paired
open Finset Subdivision.LineCore
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] {g : E → V × V}

def rowUse (x : E → Bool) (D : Finset E) (b : Bool) (e : E) : ℕ :=
  if x e = b then 1 else if e ∈ D then 2 else 0

omit [Fintype E] [DecidableEq V] in
theorem rowUse_le (x : E → Bool) (D : Finset E) (b : Bool) (e : E) :
    rowUse x D b e ≤ 2 := by unfold rowUse; split_ifs <;> decide

omit [Fintype E] [DecidableEq V] in
theorem rowUse_sum (x : E → Bool) (D : Bool → Finset E) (e : E) :
    (∑ b, rowUse x (D b) b e) ≤ 1 + 2 * ∑ b, if e ∈ D b then 1 else 0 := by
  rw [Fintype.sum_bool,Fintype.sum_bool]
  cases hx : x e <;> simp [rowUse,hx] <;> split_ifs <;> decide

omit [DecidableEq V] in
theorem rowUse_set (x : E → Bool) (D : Finset E) (b : Bool) :
    (univ.filter fun e => 0 < rowUse x D b e) = color x b ∪ D := by
  ext e
  simp only [mem_filter,mem_union,mem_univ,true_and,color,rowUse]
  split_ifs <;> simp_all

omit [Fintype E] [DecidableEq V] in
theorem rowUse_odd (x : E → Bool) (D : Finset E) (b : Bool) (e f : E) :
    Odd (rowUse x D b e + rowUse x D b f) ↔ x e ≠ x f := by
  simp only [rowUse]
  by_cases he : e ∈ D <;> by_cases hf : f ∈ D <;>
    simp only [he,hf,if_true,if_false] <;> cases x e <;> cases x f <;> cases b <;> decide

theorem rowUse_even {x : E → Bool} (h : Parity g x) (hg : Quartic g)
    (D : Finset E) (b : Bool) (v : V) :
    Even (∑ e ∈ star g v, rowUse x D b e) := by
  have he : (∑ e ∈ star g v, ((x e).toNat : ZMod 2)) = 0 := by
    rw [← Nat.cast_sum]
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (even_iff_two_dvd.mp (h v))
  have hk (e) : (rowUse x D b e : ZMod 2) = (x e).toNat + ((!b).toNat : ZMod 2) := by
    unfold rowUse
    by_cases he : e ∈ D <;> simp only [he,if_true,if_false] <;>
      cases x e <;> cases b <;> decide
  rw [even_iff_two_dvd, ← ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_sum]
  simp only [hk,sum_add_distrib,he,sum_const,hg.degree,nsmul_eq_mul,zero_add]
  cases b <;> decide

variable [Fintype V] {R : Equiv.Perm (V × Bool)}

theorem rotation_star (hR : ∀ a, a.1 ≠ (R a).1) (i : V) :
    star (fun a => (a.1,(R a).1)) i = incident R i := by
  ext a
  by_cases hi : a.1 = i
  · have hn : (R a).1 ≠ i := fun he => hR a (hi.trans he.symm)
    simp [star,incident,hi,hn]
  simp [star,incident,hi]

theorem rotation_quartic (hR : ∀ a, a.1 ≠ (R a).1)
    (h4 : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun a => f a.1 ≠ f (R a).1).card) :
    Quartic (fun a => (a.1,(R a).1)) := by
  refine ⟨fun v => ?_,fun f hf => ?_⟩
  · rw [rotation_star hR]
    exact (Subdivision.LineCore.split hR v).2.2.2.2
  simpa only [boundary,jump,card_filter,ite_not] using h4 f hf

theorem rotation_pair (hR : ∀ a, a.1 ≠ (R a).1) (v : V) :
    let g := fun a => (a.1,(R a).1)
    (v,false) ∈ star g v ∧ R.symm (v,false) ∈ star g v ∧ (v,false) ≠ R.symm (v,false) := by
  dsimp only
  rw [rotation_star hR]
  refine ⟨by simp [incident],by simp [incident],?_⟩
  intro h
  exact hR (v,false) (congrArg Prod.fst ((R.eq_symm_apply).mp h).symm)

#print axioms rowUse_even
#print axioms rotation_quartic

end
end RailBridge.Paired

/-!
# A split cover from one marked distribution

The copies of an edge in the two complementary colors have opposite parity.
A doubled edge joins components and preserves the parity at each mark.
-/

namespace RailBridge.Paired
open Finset Subdivision.LineCore
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {R : Equiv.Perm (V × Bool)}

/-- The mean multiplicity of each edge is at most two thirds minus one sixth of the reciprocal order.
The two rows for each sample have complementary odd supports. -/
theorem ColorRank.strict_split {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {x : Ω → V × Bool → Bool}
    (hR : ∀ a, a.1 ≠ (R a).1)
    (h4 : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun a => f a.1 ≠ f (R a).1).card)
    (hr : ColorRank (fun a => (a.1,(R a).1)) p x)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hx : ∀ i, Parity (fun a => (a.1,(R a).1)) (x i))
    (hm : ∀ v, 2/3 ≤ sep p x (v,false) (R.symm (v,false))) :
    let n := Fintype.card V
    ∃ k : ℕ, 0 < k ∧ ∃ f : Fin (3*k) → V × Bool → ℕ,
      (∀ j v, Even (∑ e ∈ incident R v, f j e)) ∧ OddQuota R f ∧
      (∀ j, Connected (fun a => (a.1,(R a).1)) (univ.filter fun e => 0 < f j e)) ∧
      (∀ j e, f j e ≤ 2) ∧
      (∀ e, 2 * n * (∑ j, f j e) + k ≤ 4 * n * k) ∧
      ∃ t : Equiv.Perm (Fin (3*k)), Function.Involutive t ∧
        ∀ j e, Odd (f j e + f (t j) e) := by
  intro n
  have hn : 0 < n := Fintype.card_pos
  have hg := rotation_quartic hR h4
  obtain ⟨q,hq,X,D,he,hc,hb,hs⟩ := hr.list hg hp ht hx hm
  let k := 4*n*q
  let I := Fin (6*n*q)
  let u : Fin (3*k) ≃ I × Bool :=
    Fintype.equivOfCardEq (by simp [I,k]; ring)
  let Y (i : I × Bool) := rowUse (X i.1) (D i.1 i.2) i.2
  let f (j : Fin (3*k)) := Y (u j)
  refine ⟨k,by unfold k; positivity,f,fun j v => ?_,fun v => ?_,fun j => ?_,
    fun j e => rowUse_le _ _ _ _,fun e => ?_,?_⟩
  · rw [← rotation_star hR]
    exact rowUse_even (he (u j).1) hg _ _ _
  · have hodd (j : Fin (3*k)) :
        Odd (∑ e ∈ side R (v,false), f j e) ↔
          X (u j).1 (v,false) ≠ X (u j).1 (R.symm (v,false)) := by
      rw [side_sum_symm hR]
      exact rowUse_odd _ _ _ _ _
    let bad (i : I) := if X i (v,false) = X i (R.symm (v,false)) then 1 else 0
    have ht' : (univ.filter fun j => Odd (∑ e ∈ side R (v,false), f j e)).card +
        2 * ∑ i, bad i = 3*k := by
      have hsum : (∑ j, bad (u j).1) = 2 * ∑ i, bad i := by
        rw [u.sum_comp (fun a => bad a.1),Fintype.sum_prod_type]
        simp [two_mul,sum_add_distrib]
      rw [← hsum,card_filter,← sum_add_distrib]
      calc
        _ = ∑ _ : Fin (3*k), 1 := by
          refine sum_congr rfl fun j _ => ?_
          simp only [hodd,bad,ite_not]
          split <;> simp
        _ = _ := by simp
    have hle : ∑ i, bad i ≤ q * (2*n) := hs v
    have hsize : 2 * (q * (2*n)) = k := by dsimp [k]; ring
    omega
  · dsimp only [f,Y]
    rw [rowUse_set]
    exact hc _ _
  · have hsum : (∑ j, f j e) ≤ 6*n*q + 2 * (q * (n-1)) := by
      simp only [f]
      rw [u.sum_comp (fun a => Y a e),Fintype.sum_prod_type]
      refine le_trans (sum_le_sum fun i _ => rowUse_sum (X i) (D i) e) ?_
      rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one]
      rw [show Fintype.card I = 6*n*q from Fintype.card_fin _]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hb e)) _
    have hq' : q * (n-1) + q = q*n := by
      rw [← Nat.mul_succ]
      congr 1; omega
    unfold k
    nlinarith [Nat.mul_le_mul_left (2*n) hsum,congrArg (fun a => 4*n*a) hq']
  · let ex : Equiv.Perm (I × Bool) :=
      ⟨fun a => (a.1,!a.2),fun a => (a.1,!a.2),by simp [Function.LeftInverse],
        by simp [Function.RightInverse,Function.LeftInverse]⟩
    refine ⟨(u.trans ex).trans u.symm, fun j => ?_,fun j e => ?_⟩
    · simp [ex]
    · simp only [f,Equiv.trans_apply,Equiv.apply_symm_apply]
      generalize u j = a
      obtain ⟨i,b⟩ := a
      change Odd (rowUse (X i) (D i b) b e + rowUse (X i) (D i (!b)) (!b) e)
      unfold rowUse
      cases X i e <;> cases b <;> simp <;> split_ifs <;> decide

/-- The marked law on the graph of a rotation gives a split cover for that rotation. -/
theorem Marked.split_cover (hR : ∀ a, a.1 ≠ (R a).1)
    (h4 : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun a => f a.1 ≠ f (R a).1).card)
    (hm : Marked (fun a => (a.1,(R a).1))) :
    ∃ k, 0 < k ∧ SplitCover R k := by
  obtain ⟨Ω,hΩ,p,x,hp,ht,hx,hr,ha,_⟩ := hm (fun v => (v,false))
    (fun v => R.symm (v,false)) (rotation_pair hR)
  obtain ⟨k,hk,f,he,ho,hc,hb,hl,_⟩ := hr.strict_split hR h4 hp ht hx (fun v => (ha v).ge)
  refine ⟨k,hk,f,he,ho,hc,hb,fun e => ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Fintype.card V by positivity)
  exact (Nat.le_of_add_right_le (hl e)).trans_eq (by ring)

#print axioms ColorRank.strict_split
#print axioms Marked.split_cover

end
end RailBridge.Paired
