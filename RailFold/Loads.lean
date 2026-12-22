import RailFold.Repair
import ParallelLoads
import FixedLift.Contract
import RailFold.Feasible

/-!
# Integer loads across a list of walks

Only the free copies require an assignment across rows.
The two total capacities suffice for that assignment.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open Subdivision

variable {V E : Type} [Fintype E]

private def bits (f : V → Bool) (v : V) : ZMod 2 := if f v then 1 else 0

private theorem bit_count (g : E → V × V) (h : E → ℕ) (f : V → Bool) :
    ((∑ e, if f (g e).1 ≠ f (g e).2 then h e else 0 : ℕ) : ZMod 2) =
    ∑ e, (h e : ZMod 2) * (bits f (g e).1 + bits f (g e).2) := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  unfold bits
  cases f (g e).1 <;> cases f (g e).2 <;> simp [zmod_two_double]

theorem row_iff (g : E → V × V) (h : E → ℕ) :
    Row g h ↔ ∀ f : V → Bool, PathSubtour.Nonconstant f →
      let t := ∑ e, if f (g e).1 ≠ f (g e).2 then h e else 0
      2 ≤ t ∧ Even t := by
  constructor
  · intro H f hf
    let t := ∑ e, if f (g e).1 ≠ f (g e).2 then h e else 0
    have he : Even t := ZMod.eq_zero_iff_even.mp ((bit_count g h f).trans (H.even _))
    have hp : t ≠ 0 := by
      intro hz
      obtain ⟨v,w,hvw⟩ := hf
      refine hvw (H.conn f (fun e h0 => ?_) v w)
      have h1 := (sum_eq_zero_iff_of_nonneg
        (s := univ) (f := fun j => if f (g j).1 ≠ f (g j).2 then h j else 0)
        (fun _ _ => Nat.zero_le _)).mp hz e (mem_univ e)
      by_contra hn
      simp [hn,h0.ne'] at h1
    refine ⟨?_,he⟩
    change 2 ≤ t
    rw [Nat.even_iff] at he
    omega
  intro H
  constructor
  · intro f
    let a := fun v => decide (f v = 1)
    have ha : bits a = f := by
      funext v
      have ht : ∀ x : ZMod 2, (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by decide
      exact ht (f v)
    rw [← ha,← bit_count]
    apply ZMod.eq_zero_iff_even.mpr
    by_cases he : PathSubtour.Nonconstant a
    · exact (H a he).2
    · unfold PathSubtour.Nonconstant at he
      push_neg at he
      have ht (e : E) := he (g e).1 (g e).2
      simp [ht]
  · intro f he v w
    by_contra hn
    have hh := (H f ⟨v,w,hn⟩).1
    have ht : (∑ e, if f (g e).1 ≠ f (g e).2 then h e else 0) = 0 := by
      apply sum_eq_zero
      intro e _
      by_cases h0 : h e = 0
      · simp [h0]
      · simp [he e (Nat.pos_of_ne_zero h0)]
    rw [ht] at hh
    omega

variable {J : Type} [Fintype J]

/-- Fill the two quotas after all forced copies have a tip. -/
private theorem allocate {s t f : J → ℕ} {a b : ℕ}
    (hs : ∑ j, s j ≤ a) (ht : ∑ j, t j ≤ b)
    (hw : ∑ j, (s j + t j + f j) ≤ a+b) :
    ∃ p q : J → ℕ, (∀ j, p j + q j = f j) ∧
      ∑ j, (s j + p j) ≤ a ∧ ∑ j, (t j + q j) ≤ b := by
  let c := fun v : Bool => if v then a - ∑ j, s j else b - ∑ j, t j
  have hcap : ∑ j, f j ≤ ∑ v, c v := by
    rw [Fintype.sum_bool]
    simp only [c,if_true,Bool.false_eq_true,if_false]
    rw [sum_add_distrib,sum_add_distrib] at hw
    omega
  obtain ⟨d,hf,hd⟩ := slots f c hcap
  refine ⟨fun j => d j true,fun j => d j false,fun j => ?_,?_,?_⟩
  · simpa only [Fintype.sum_bool] using hf j
  · have hh : ∑ j, d j true ≤ a - ∑ j, s j := hd true
    rw [sum_add_distrib]
    omega
  · have hh : ∑ j, d j false ≤ b - ∑ j, t j := hd false
    rw [sum_add_distrib]
    omega

variable {n : ℕ} [DecidableEq V] {S : Site V E n}

private theorem mass_bound {r : J → ℕ} {h : J → E → ℕ} {B : E → ℕ}
    (v : V) (hr : ∀ j, r j ≤ S.mass (h j) v)
    (hb : ∀ e, ∑ j, h j e ≤ B e) : ∑ j, r j ≤ S.mass B v := by
  apply (sum_le_sum (fun j _ => hr j)).trans
  unfold Site.mass
  rw [sum_comm]
  refine sum_le_sum (fun e _ => ?_)
  by_cases he : (S.g e).2 = v
  · simpa only [if_pos he] using hb e
  · simp [he]

theorem list_repair {B : E → ℕ} {K a b : ℕ} (ha : S.mass B S.b = a)
    (hb : S.mass B S.a = b) (hk : a + b = K)
    {r : J → E ⊕ Fin n ⊕ Unit → ℕ}
    (hr : ∀ j, Row S.front (r j))
    (hw : ∀ e, ∑ j, r j e ≤ pack B (fun _ => K) (fun _ => K) e) :
    ∃ l : J → E ⊕ Fin n ⊕ Bool → ℕ, (∀ j, Row S.back (l j)) ∧
      ∀ e, ∑ j, l j e ≤ pack B (fun _ => K) (fun c : Bool => if c then a else b) e := by
  let h := fun j e => r j (.inl e)
  let d := fun j i => r j (.inr (.inl i))
  let m := fun j => r j (.inr (.inr ()))
  have h0 (j : J) : Row S.front (pack (h j) (d j) (fun _ => m j)) := by
    convert hr j using 1
    funext z
    rcases z with e|i|⟨⟩ <;> rfl
  have hh (e : E) : ∑ j, h j e ≤ B e := hw (.inl e)
  choose s t f hs ht hm hr' using fun j => repair (h0 j)
  have hma : ∑ j, s j ≤ a := (mass_bound S.b hs hh).trans_eq ha
  have hmb : ∑ j, t j ≤ b := (mass_bound S.a ht hh).trans_eq hb
  have ht' : ∑ j, (s j + t j + f j) ≤ a + b := by
    rw [hk]
    exact (sum_le_sum (fun j _ => hm j)).trans (hw (.inr (.inr ())))
  obtain ⟨p,q,hpq,hp,hq⟩ := allocate hma hmb ht'
  choose d' hd' hu using fun j => hr' j _ _ (hpq j)
  refine ⟨fun j => pack (h j) (d' j)
      (fun z : Bool => if z then s j + p j else t j + q j),hu,?_⟩
  rintro (e|i|z)
  · exact hh e
  · exact (sum_le_sum (fun j _ => hd' j i)).trans (hw (.inr (.inl i)))
  · cases z
    · exact hq
    · exact hp

open FractionalCuts

/-- Keep the specified list length and the same multiplier on the edge table. -/
theorem walk_packing [Fintype V] {x y : V → V → ℝ} {N K a b : ℕ} {B : E → ℕ}
    (hx : SubtourFeasible x) (hy : SubtourFeasible y)
    (ha : S.mass B S.b = a) (hb : S.mass B S.a = b) (hk : a + b = K)
    (hfront : ∀ e, (S.front e).1 ≠ (S.front e).2)
    (hback : ∀ e, (S.back e).1 ≠ (S.back e).2)
    (cx : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      K * objective c x = ∑ e,
        (pack B (fun _ => K) (fun z : Bool => if z then a else b) e : ℕ) *
          c (S.back e).1 (S.back e).2)
    (cy : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      K * objective c y = ∑ e,
        (pack B (fun _ => K) (fun _ => K) e : ℕ) * c (S.front e).1 (S.front e).2)
    (H : WalkPacking y N K) : WalkPacking x N K := by
  obtain ⟨r,hb',hr⟩ := (walk_budget_iff_edge_loads hy S.front hfront _ cy).mp H
  obtain ⟨l,hl,hw⟩ := list_repair ha hb hk (fun j => (row_iff _ _).mpr (hr j)) hb'
  exact (walk_budget_iff_edge_loads hx S.back hback _ cx).mpr
    ⟨l,hw,fun j => (row_iff _ _).mp (hl j)⟩

#print axioms walk_packing

end
end RailFold

/-!
## Parallel contacts and integer budgets

Each external edge keeps its own capacity, even when two external edges have the same ends.
The contact totals determine the two link capacities.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open PathSubtour FractionalCuts
variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {w : E → ℝ} {a b : ℝ}
open PairMeanCost Subdivision

private theorem mass_cast {K : ℕ} {B : E → ℕ} (hB : ∀ e, (B e : ℝ) = K * w e)
    (S : Site V E n) (v : V) : ((S.mass B v : ℕ) : ℝ) = K * S.mass w v := by
  simp [Site.mass,mul_sum,hB,mul_ite]

omit [DecidableEq V] in
private theorem scale_sum {B : E → ℕ} {K : ℕ} (hB : ∀ e, (B e : ℝ) = K * w e)
    (g : E → V × V) (c : V → V → ℝ) :
    K * (∑ e, w e * c (g e).1 (g e).2) = ∑ e, (B e : ℝ) * c (g e).1 (g e).2 := by
  simp only [mul_sum,hB,mul_assoc]

theorem scale_back [Fintype V] {B : E → ℕ} {K N : ℕ}
    (H : SubtourFeasible (initial S w a b)) (hg : ∀ e, (S.g e).1 ≠ (S.g e).2)
    (hn : ∀ e, 0 ≤ w e) (hu : a+b=1) (hB : ∀ e, (B e : ℝ) = K * w e)
    (hL : WalkPacking (straight S w) N K) :
    WalkPacking (initial S w a b) N K := by
  obtain ⟨ha,hb⟩ := contact_totals H hu
  have h1 : ((S.mass B S.b : ℕ) : ℝ) = K*a := by rw [mass_cast hB,ha]
  have h2 : ((S.mass B S.a : ℕ) : ℝ) = K*b := by rw [mass_cast hB,hb]
  have hh : S.mass B S.b + S.mass B S.a = K := by
    have ht : ((S.mass B S.b : ℕ) : ℝ) + ((S.mass B S.a : ℕ) : ℝ) = K := by
      rw [h1,h2,← mul_add,hu,mul_one]
    exact_mod_cast ht
  refine walk_packing H (straight_feasible H hg hn hu) rfl rfl hh (S.front_ne hg) (S.back_ne hg)
    (fun c cs => ?_) (fun c cs => ?_) hL
  · rw [initial,edges_cost _ _ cs]
    apply scale_sum
    rintro (e|i|v)
    · exact hB _
    · simp [pack]
    · cases v <;> simp [pack,h1,h2]
  · rw [straight,edges_cost _ _ cs]
    apply scale_sum
    rintro (e|i|v)
    · exact hB _
    · simp [pack]
    · simp [pack]

private theorem edges_grid {K : ℕ} {B : E → ℕ} (hB : ∀ e, (B e : ℝ) = K * w e)
    (g : E → V × V) : NatScaled K (edges g w) := by
  intro v t
  refine ⟨∑ e, B e * TourCertificate.edgeUse v t (g e).1 (g e).2,?_⟩
  unfold edges
  rw [mul_sum,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp [TourCertificate.edgeUse,edgeInd,hB,mul_assoc,eq_comm,and_comm]

theorem scale_front {B : E → ℕ} {K : ℕ} (hB : ∀ e, (B e : ℝ) = K * w e)
    (S : Site V E n) : NatScaled K (straight S w) := by
  apply edges_grid (B := pack B (fun _ => K) (fun _ => K))
  rintro (e|i|v)
  · exact hB _
  · simp [pack]
  · simp [pack]

#print axioms scale_back

end
end RailFold
