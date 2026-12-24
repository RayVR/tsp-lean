import BranchRows.BlockCuts
import BranchRows.Response
import BranchRows.Laws
import BranchRows.Tables
import FrameCover
import JointRankLaw
import PriceAtoms

/-!
# Connectivity outside one block vertex

The frame connects the blocks after deletion of one block vertex.
Paths within the blocks connect all other vertices to that exterior.
-/

namespace RailBridge.Branch
open Finset Paired
open Generic
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]
  {d : B × Fin 3 ≃ E × Bool} {k : ℕ}

/-- The colored block network stays connected after deletion of one vertex. -/
theorem colored_away (hd : Distinct d) (F : Frame d none k)
    (t : B → Bool) (z : E → Bool) (R : B → TableInk Menu) (r : B) (u : Hub)
    (hf : ∀ (i : Fin (3 * k)) (c : Bool) (q : B → Bool),
      (∀ e, (e ∉ F.M i ∨ F.sign i (cable d e).1 = c) →
        (cable d e).1 ≠ r → (cable d e).2 ≠ r →
          q (cable d e).1 = q (cable d e).2) →
      ∀ a, a ≠ r → ∀ b, b ≠ r → q a = q b)
    (ha : ∀ b, b ≠ r → Across (pairedLayout (t b)) (R b))
    (hb : ToExterior (pairedLayout (t r)) (R r) u) (x : Draw E k) (c : Bool) :
    Away (blocks d t z) (r,u)
      (color (colored F z R x) c ∪ repairs F t z R r x) := by
  intro f hflat
  let m (b : B) := pick F (bias F z) b x
  let q (b : B) := f (b,(false,0))
  have hblock (b : B) (hbr : b ≠ r) (v w : Hub) : f (b,v) = f (b,w) := by
    apply ha b hbr (m b) (c ^^ F.sign x.1 b) (fun v => f (b,v))
    intro a hcolor
    apply hflat (.inl (b,a))
    · apply mem_union.mpr
      rcases hcolor with hcolor | hfix
      · left
        simp only [color,mem_filter,mem_univ,true_and,colored,paint]
        rw [hcolor]
        cases c <;> cases F.sign x.1 b <;> decide
      · right
        apply mem_union_left
        apply mem_image.mpr
        refine ⟨(b,a),mem_filter.mpr ⟨mem_univ _,hfix⟩,rfl⟩
    · simp [blocks,hbr]
    · simp [blocks,hbr]
  have hq : ∀ a, a ≠ r → ∀ b, b ≠ r → q a = q b := by
    apply hf x.1 c q
    intro e he hr₁ hr₂
    let j : Bool := if e ∈ F.M x.1 then false else x.2.2 e ^^ c
    have hcol : colored F z R x (.inr (e,j)) = c := by
      by_cases heM : e ∈ F.M x.1
      · have hs := he.resolve_left (not_not.mpr heM)
        simpa [colored,sideBit,j,heM,cable] using hs
      · simp [colored,sideBit,j,heM]
    have hedge : .inr (e,j) ∈
        color (colored F z R x) c ∪ repairs F t z R r x := by
      apply mem_union_left
      simpa [color] using hcol
    have heq := hflat (.inr (e,j)) hedge
      (by
        intro heq
        apply hr₁
        simpa [blocks,tipAt,cable] using congrArg Prod.fst heq)
      (by
        intro heq
        apply hr₂
        simpa [blocks,tipAt,cable] using congrArg Prod.fst heq)
    exact (hblock (cable d e).1 hr₁ (false,0) (tipAt d t z e false j).2).trans
      (heq.trans (hblock (cable d e).2 hr₂ (false,0)
        (tipAt d t z e true j).2).symm)
  let e₀ : E := (d (r,0)).1
  let base : B := if (cable d e₀).1 = r then (cable d e₀).2 else (cable d e₀).1
  have hbase : base ≠ r := by
    have hn := cable_ne hd e₀
    by_cases h₁ : (cable d e₀).1 = r
    · simp only [base,if_pos h₁]
      exact fun h₂ => hn (h₁.trans h₂.symm)
    · simp [base,h₁]
  let out := q base
  have hroot (v : Hub) (hv : v ≠ u) : f (r,v) = out := by
    apply hb (m r) (c ^^ F.sign x.1 r) (fun v => f (r,v)) out
    · intro a h₁ h₂ hcolor
      apply hflat (.inl (r,a))
      · apply mem_union.mpr
        rcases hcolor with hcolor | hfix
        · left
          simp only [color,mem_filter,mem_univ,true_and,colored,paint]
          rw [hcolor]
          cases c <;> cases F.sign x.1 r <;> decide
        · right
          apply mem_union_left
          apply mem_image.mpr
          refine ⟨(r,a),mem_filter.mpr ⟨mem_univ _,hfix⟩,rfl⟩
      · simpa [blocks] using h₁
      · simpa [blocks] using h₂
    · intro v hv hlead
      let p := linkAt d t z r v
      let h := (d (r,(sockets (t r) v).1)).2
      have htip : tipAt d t z p.1 h p.2 = (r,v) := tipAt_link d t z r v
      have hother : (tipAt d t z p.1 (!h) p.2).1 ≠ r := by
        have hn := cable_ne hd p.1
        have hcur : (tipAt d t z p.1 h p.2).1 = r := congrArg Prod.fst htip
        cases hh : h
        · have hdif : (tipAt d t z p.1 false p.2).1 ≠
              (tipAt d t z p.1 true p.2).1 := by
            simpa [tipAt,cable] using hn
          have hcur' : (tipAt d t z p.1 false p.2).1 = r := by simpa [hh] using hcur
          exact fun heq => hdif (hcur'.trans heq.symm)
        · have hdif : (tipAt d t z p.1 false p.2).1 ≠
              (tipAt d t z p.1 true p.2).1 := by
            simpa [tipAt,cable] using hn
          have hcur' : (tipAt d t z p.1 true p.2).1 = r := by simpa [hh] using hcur
          exact fun heq => hdif (heq.trans hcur'.symm)
      have hedge : .inr p ∈
          color (colored F z R x) c ∪ repairs F t z R r x := by
        apply mem_union.mpr
        rcases hlead with hlead | hfix
        · left
          have hc := colored_link F t z R x r v
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          change colored F z R x (.inr (linkAt d t z r v)) = c
          rw [hc,hlead]
          simp
        · right
          apply mem_union_right
          apply mem_image.mpr
          refine ⟨v,mem_filter.mpr ⟨mem_univ _,hfix⟩,rfl⟩
      have heq : f (r,v) = f (tipAt d t z p.1 (!h) p.2) := by
        cases hh : h
        · have htip' : tipAt d t z p.1 false p.2 = (r,v) := by simpa [hh] using htip
          have hflat' := hflat (.inr p) hedge
            (by
              intro heq
              change tipAt d t z p.1 false p.2 = (r,u) at heq
              exact hv (Prod.mk.inj (htip'.symm.trans heq)).2)
            (by
              intro heq
              change tipAt d t z p.1 true p.2 = (r,u) at heq
              have hother' : (tipAt d t z p.1 true p.2).1 ≠ r := by
                simpa [hh] using hother
              exact hother' (congrArg Prod.fst heq))
          change f (tipAt d t z p.1 false p.2) =
            f (tipAt d t z p.1 true p.2) at hflat'
          rw [htip'] at hflat'
          simpa [hh] using hflat'
        · have htip' : tipAt d t z p.1 true p.2 = (r,v) := by simpa [hh] using htip
          have hflat' := hflat (.inr p) hedge
            (by
              intro heq
              change tipAt d t z p.1 false p.2 = (r,u) at heq
              have hother' : (tipAt d t z p.1 false p.2).1 ≠ r := by
                simpa [hh] using hother
              exact hother' (congrArg Prod.fst heq))
            (by
              intro heq
              change tipAt d t z p.1 true p.2 = (r,u) at heq
              exact hv (Prod.mk.inj (htip'.symm.trans heq)).2)
          change f (tipAt d t z p.1 false p.2) =
            f (tipAt d t z p.1 true p.2) at hflat'
          rw [htip'] at hflat'
          simpa [hh] using hflat'.symm
      calc
        f (r,v) = f (tipAt d t z p.1 (!h) p.2) := heq
        _ = q (tipAt d t z p.1 (!h) p.2).1 :=
          (hblock _ hother _ _).symm
        _ = out := hq _ hother base hbase
    · exact hv
  intro a b ha' hb'
  have hall (v : B × Hub) (hv : v ≠ (r,u)) : f v = out := by
    by_cases hvr : v.1 = r
    · have hhub : v.2 ≠ u := by
        intro heq
        apply hv
        exact Prod.ext hvr heq
      exact (Prod.eta v) ▸ hvr ▸ hroot v.2 hhub
    · exact (hblock v.1 hvr v.2 (false,0)).trans (hq v.1 hvr base hbase)
  exact (hall a ha').trans (hall b hb').symm

#print axioms colored_away
end
end RailBridge.Branch

/-!
# Each edge has a single source of repairs

Two different blocks cannot charge the same edge. Internal edges belong to
one block. Only the block with the root can charge an external edge.
-/

namespace RailBridge.Branch
open Finset Paired
open Generic
noncomputable section

variable {B E : Type} {d : B × Fin 3 ≃ E × Bool} {t : B → Bool} {z : E → Bool}
variable [Fintype E] [DecidableEq E] {k : ℕ}
variable [Fintype B] [DecidableEq B] {R : B → TableInk Menu}
  {r : B} {u : Hub} {s : Fin 4}
    {p : B → Hub → Fin 4 → ℝ}

omit [DecidableEq B] [Fintype B] in
private theorem mass_cap (F : Frame d none k) (hd : Distinct d)
    (z : E → Bool) (b : B) (f : Menu → Bool) (h : menuTally f ≤ 2) :
    (∑ x : Draw E k, mass E k x * if f (pick F (bias F z) b x) then 1 else 0) ≤ 1 / 6 := by
  rw [pick_average F hd (bias F z) b (fun m => if f m then 1 else 0)]
  have hh : (∑ m, if f m then (1:ℝ) else 0) = menuTally f := by
    rw [menuTally_eq,Nat.cast_sum]
    refine sum_congr rfl fun m _ => ?_
    cases f m <;> simp
  rw [hh]
  have hc : (menuTally f : ℝ) ≤ 2 := by exact_mod_cast h
  linarith

theorem repair_frequency (F : Frame d none k) (hd : Distinct d) (z : E → Bool)
    (h : ∀ b, BlockLaw (pairedLayout (t b)) (R b)
      (if b = r then some u else none) s (p b))
    (e : BlockEdge B E) :
    Use (mass E k) (repairs F t z R r) e ≤ 1 / 6 := by
  unfold Use
  rcases e with ⟨b,a⟩|l
  · simpa [repairs,mul_ite] using
      mass_cap F hd z b (fun m => (R b).fix m a) ((h b).insideCap a)
  · by_cases he : ∃ v, linkAt d t z r v = l
    · obtain ⟨v, rfl⟩ := he
      simpa [repairs,mul_ite, (linkAt_injective hd t z r).eq_iff] using
        mass_cap F hd z r (fun m => (R r).leadFix m v) ((h r).linkCap v)
    · push_neg at he
      simp [repairs,he]

theorem repair_allowance (F : Frame d none k) (hd : Distinct d) (z : E → Bool)
    (h : ∀ b, BlockLaw (pairedLayout (t b)) (R b)
      (if b = r then some u else none) s (p b))
    {w : BlockEdge B E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (∑ x, mass E k x * (6 * ∑ e ∈ repairs F t z R r x, w e)) ≤ ∑ e, w e := by
  simp_rw [mul_left_comm _ (6 : ℝ)]
  rw [← mul_sum, ← use_price, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (hw e)
  linarith only [repair_frequency F hd z h e]

end
end RailBridge.Branch

/-!
# Root prices on arbitrary cubic networks of complete bipartite blocks
-/

namespace RailBridge.Branch
open Finset Paired
open Generic
noncomputable section

variable {B E : Type} {d : B × Fin 3 ≃ E × Bool} {t : B → Bool} {z : E → Bool}
variable [Fintype E] [DecidableEq E] {k : ℕ}
variable [Fintype B] [DecidableEq B] {R : B → TableInk Menu}
  {r : B} {u : Hub} {s : Fin 4}
    {p : B → Hub → Fin 4 → ℝ}

private theorem colored_parity (hd : Distinct d) (F : Frame d none k) (z : E → Bool)
    (h : ∀ b, BlockLaw (pairedLayout (t b)) (R b)
      (if b = r then some u else none) s (p b))
    (x : Draw E k) : Parity (blocks d t z) (colored F z R x) := by
  rintro ⟨b,v⟩
  rw [← portsAt_star hd, sum_image (portsAt_injective d t z b v).injOn]
  change Even (∑ j, ((colored F z R x ∘ portsAt d t z b v) j).toNat)
  rw [colored_star]
  exact even_switch_four _ _ ((h b).even _ v)

omit [Fintype B] [DecidableEq B] in
private theorem mean_state (hd : Distinct d) (F : Frame d none k) (z : E → Bool)
    (R : B → TableInk Menu) (b : B) (v : Hub) (q : Fin 4 → ℝ) :
    (∑ x, mass E k x * q (cutState (colored F z R x ∘ portsAt d t z b v))) =
      (∑ m, q (cutState ((R b).starBits (pairedLayout (t b)) m v))) / 12 := by
  simp_rw [colored_star,cutState_flip]
  exact pick_average F hd (bias F z) b
    (fun m => q (cutState ((R b).starBits (pairedLayout (t b)) m v)))

/-- Every vertex admits a root reply. Both the local layouts and the
bijection between the two links of each pair can vary independently. -/
theorem blocks_rooted (hd : Distinct d) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) (a : B × Hub) :
    RootedPrices (blocks d t z) a := by
  rcases a with ⟨r,u⟩
  letI : Nonempty B := ⟨r⟩
  intro w hw C hC h0
  obtain ⟨k,F,hf⟩ := frame_away d hd hc r
  choose p hp hc' using fun b v =>
    (hC (b,v)).read (portsAt_injective d t z b v) (portsAt_star hd t z b v)
  apply reply_of_mixtures hC (portsAt_injective d t z r u) (portsAt_star hd t z r u)
  intro s
  choose R h using fun b =>
    Generic.block_rows (pairedLayout (t b)) (if b = r then some u else none) s
      (by
        by_cases hbr : b = r
        · subst b
          simpa using exterior_offers (t r) u s
        · simpa [hbr] using whole_offers (t b))
      (p b) (hp b)
  have hpar := colored_parity hd F z h
  have ha (b) (hb : b ≠ r) : Across (pairedLayout (t b)) (R b) :=
    (h b).through (if_neg hb)
  have hb := (h r).outside u (if_pos rfl)
  refine ⟨Draw E k,inferInstance,mass E k,colored F z R,repairs F t z R r,
    fun x => ?_,mass_total F.pos,hpar,colored_away hd F t z R r u hf ha hb,?_,?_⟩
  · unfold mass
    positivity
  · intro q
    rw [mean_state hd,(h r).root u (if_pos rfl) q]
    simp only [pairedLayout]
    ring
  · simp only [mul_add,sum_add_distrib]
    refine add_le_of_le_of_nonpos (repair_allowance F hd z h hw) ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_nonpos ?_
    rintro ⟨b,v⟩ _
    by_cases he : (b,v) = (r,u)
    · simp [he,h0]
    simp_rw [fun x => hc' b v _ (hpar x (b,v))]
    rw [mean_state hd]
    have hn : some v ≠ (if b = r then some u else none) := by
      split
      next hbr => exact fun e => he (Prod.ext hbr (Option.some.inj e))
      next => simp
    exact div_nonpos_of_nonpos_of_nonneg ((h b).cost v hn) (by norm_num)

open FractionalCuts TSPRealTours in
/-- One tour law works for all symmetric metrics on the same network. -/
theorem blocks_tours (hd : Distinct d) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) (a : B × Hub) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List (B × Hub)),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour a (l i)) ∧
      ∀ c : B × Hub → B × Hub → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c a (l i) a) ≤
        (4 / 3 - 2 / (3 * (Fintype.card (B × Hub) : ℝ))) *
          objective c (graphPoint 4 (blocks d t z)) := by
  letI : Nonempty B := ⟨a.1⟩
  letI : Nontrivial (B × Hub) := ⟨(a.1,false,0),(a.1,true,0),by simp⟩
  exact half_tours_of_rooted_prices (blocks_quartic hd hc t z)
    (blocks_loopless hd t z) (blocks_rooted hd hc t z) a

#print axioms blocks_rooted
#print axioms blocks_tours

end
end RailBridge.Branch
