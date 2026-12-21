import ChainRotation
import EvenLoads
import PathSlots

/-!
# The two contacts above the bottom

A split cover gives the required odd quota at the upper pair.
A correction to the endpoints at these contacts changes the external parity
to the even parity of the quotient vertex.
-/

namespace TightChain
open Finset FractionalCuts RailBridge RailBridge.Subdivision RailBridge.Subdivision.LineCore

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

private def upperCount (R : Equiv.Perm (I × Bool)) (f : I × Bool → ℕ) (i : I) (b : Bool) : ℕ :=
  if b then f (R.symm (i,true)) else f (i,true)

private theorem upper_quota (hR : ∀ p, p.1 ≠ (R p).1)
    {q : ℕ} {f : Fin (3*q) → I × Bool → ℕ}
    (he : ∀ j i, Even (∑ e ∈ incident R i, f j e)) (ho : OddQuota R f) (i : I) :
    2*q ≤ (univ.filter fun j => Odd
      (upperCount R (f j) i false + upperCount R (f j) i true)).card := by
  refine (ho i).trans (card_le_card ?_)
  intro j hj
  obtain ⟨_,_,hd,hu,_⟩ := LineCore.split hR i
  have h := he j i
  rw [← hu,sum_union hd,side_sum_symm hR _ (i,true),Nat.even_iff] at h
  rw [mem_filter,Nat.odd_iff] at hj ⊢
  refine ⟨hj.1,?_⟩
  simp only [upperCount,Bool.false_eq_true,↓reduceIte]
  omega

private theorem external_parity {V : Type} (hR : ∀ p, p.1 ≠ (R p).1)
    (A B : I × Bool → V) (o : I → V) (t : I → Bool → V)
    (hA : ∀ i, A (i,false) = o i) (hB : ∀ i, B (i,false) = o i)
    (ha : ∀ i, A (i,true) = t i false) (hb : ∀ i, B (i,true) = t i true)
    (f : I × Bool → ℕ) (he : ∀ i, Even (∑ e ∈ incident R i, f e)) (z : V → ZMod 2) :
    (∑ p, (f p : ZMod 2) * (z (A p) + z (B (R p)))) +
      (∑ i, ∑ b, (upperCount R f i b : ZMod 2) * (z (o i) + z (t i b))) = 0 := by
  have hrev : (∑ p, (f p : ZMod 2) * z (B (R p))) =
      ∑ p, (f (R.symm p) : ZMod 2) * z (B p) := by
    rw [← Equiv.sum_comp R (fun p => (f (R.symm p) : ZMod 2) * z (B p))]
    simp
  simp only [mul_add,sum_add_distrib] at hrev ⊢
  rw [hrev,← sum_add_distrib,Fintype.sum_prod_type]
  simp only [← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  obtain ⟨_,_,hd,hu,_⟩ := LineCore.split hR i
  have h := (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_iff_two_dvd.mp (he i))
  rw [← hu,sum_union hd,side_sum_symm hR,side_sum_symm hR] at h
  push_cast at h
  simp only [Fintype.sum_bool,hA,hB,ha,hb,upperCount,Bool.false_eq_true,↓reduceIte]
  have hz (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero _
  calc
    _ = (((f (i,false) : ZMod 2) + f (R.symm (i,false))) +
          ((f (i,true) : ZMod 2) + f (R.symm (i,true)))) * z (o i) +
        ((f (i,true) : ZMod 2) * z (t i false) + f (i,true) * z (t i false)) +
        ((f (R.symm (i,true)) : ZMod 2) * z (t i true) +
          f (R.symm (i,true)) * z (t i true)) := by ring
    _ = 0 := by simp only [h,zero_mul,hz,zero_add]

variable {W E : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Bot (W i)]
  [∀ i, Fintype (E i)]
  {A B : I × Bool → Σ i, W i}
  {P : ∀ i, Bool → E i → W i × W i}

private def chainEdges (R : Equiv.Perm (I × Bool)) (A B : I × Bool → Σ i, W i)
    (P : ∀ i, Bool → E i → W i × W i) :
    (I × Bool) ⊕ (Σ i, Bool × E i) → (Σ i, W i) × (Σ i, W i) :=
  Sum.elim (fun p => (A p,B (R p))) (fun e =>
    (⟨e.1,(P e.1 e.2.1 e.2.2).1⟩,⟨e.1,(P e.1 e.2.1 e.2.2).2⟩))

omit [∀ i, Fintype (W i)] in
private theorem paths_even (hR : ∀ p, p.1 ≠ (R p).1)
    (hA : ∀ i, A (i,false) = ⟨i,⊥⟩) (hB : ∀ i, B (i,false) = ⟨i,⊥⟩)
    (t : ∀ i, Bool → W i)
    (ha : ∀ i, A (i,true) = ⟨i,t i false⟩) (hb : ∀ i, B (i,true) = ⟨i,t i true⟩)
    (f : I × Bool → ℕ) (he : ∀ i, Even (∑ e ∈ incident R i, f e))
    (y : ∀ i, Bool → E i → ℕ)
    (hy : ∀ i, ∀ z : W i → ZMod 2,
      (∑ b, ∑ e, (y i b e : ZMod 2) * (z (P i b e).1 + z (P i b e).2)) =
        ∑ b, (upperCount R f i b : ZMod 2) * (z ⊥ + z (t i b))) :
    ∀ v, Even (loadDegree (chainEdges R A B P) (Sum.elim f (fun e => y e.1 e.2.1 e.2.2)) v) := by
  let g := chainEdges R A B P
  let a : (I × Bool) ⊕ (Σ i, Bool × E i) → ℕ := Sum.elim f (fun e => y e.1 e.2.1 e.2.2)
  have h (z : (Σ i, W i) → ZMod 2) : (∑ e, (a e : ZMod 2) * (z (g e).1 + z (g e).2)) = 0 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    refine Eq.trans ?_ (external_parity hR A B (fun i => ⟨i,⊥⟩) (fun i b => ⟨i,t i b⟩)
      hA hB ha hb f he z)
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    exact hy i (fun u => z ⟨i,u⟩)
  intro v
  change Even (loadDegree g a v)
  apply even_iff_two_dvd.mpr
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [loadDegree,Nat.cast_sum]
  refine Eq.trans ?_ (h (fun u => if u = v then 1 else 0))
  exact sum_congr rfl fun e _ => by simp [mul_add,mul_ite]

omit [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [DecidableEq I] in
private theorem paths_connected
    (hA : ∀ p, (A p).1 = p.1) (hB : ∀ p, (B p).1 = p.1)
    (f : I × Bool → ℕ)
    (hf : Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < f p))
    (y : ∀ i, Bool → E i → ℕ)
    (hy : ∀ i, ∀ h : W i → Bool, (∀ b e, 0 < y i b e → h (P i b e).1 = h (P i b e).2) →
      ∀ u v, h u = h v) :
    Connected (chainEdges R A B P)
      (univ.filter fun e => 0 < Sum.elim f (fun e => y e.1 e.2.1 e.2.2) e) := by
  intro z hz
  have block (i) (u v : W i) : z ⟨i,u⟩ = z ⟨i,v⟩ := by
    refine hy i (fun w => z ⟨i,w⟩) ?_ u v
    intro b e h
    exact hz (Sum.inr ⟨i,b,e⟩) (mem_filter.mpr ⟨mem_univ _,h⟩)
  let d (i : I) := z ⟨i,⊥⟩
  have h (u : Σ i, W i) : z u = d u.1 := block _ u.2 ⊥
  have hd : ∀ i j, d i = d j := by
    apply hf d
    intro p hp
    have he : z (A p) = z (B (R p)) :=
      hz (Sum.inl p) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩)
    rwa [h,h (B _),hA,hB] at he
  intro u v
  rw [h, h v, hd u.1 v.1]

end

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
  {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
  [∀ i, OrderBot (W i)] {x : (Σ i, W i) → (Σ i, W i) → ℝ}
  {A B : I × Bool → Σ i, W i}

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (W i)] in
private theorem lower_city (hA : ∀ p, legPort (A p) = p) (i : I) : A (i,false) = ⟨i,⊥⟩ := by
  have h := hA (i,false)
  generalize A (i,false) = u at h ⊢
  rcases u with ⟨j,v⟩
  obtain rfl : j = i := congrArg Prod.fst h
  simpa [legPort] using h

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (W i)] in
theorem upper_city (hA : ∀ p, legPort (A p) = p) (i : I) : ∃ a : W i, A (i,true) = ⟨i,a⟩ := by
  have h := hA (i,true)
  generalize A (i,true) = u at h ⊢
  rcases u with ⟨j,v⟩
  obtain rfl : j = i := congrArg Prod.fst h
  exact ⟨v,rfl⟩

theorem contact_weight (hx : SubtourFeasible x)
    (hA : ∀ p, legPort (A p) = p) (hB : ∀ p, legPort (B p) = p)
    (hz : ∀ z : (Σ i, W i) → ℝ, (∑ p, (z (A p) + z (B p))) =
        2 * ∑ u, externalMass legPort x u * z u)
    (i : I) (a b : W i) (ha : A (i,true) = ⟨i,a⟩) (hb : B (i,true) = ⟨i,b⟩) (v : W i) :
    (if ⊥ = v then (1:ℝ) else 0) +
      ((if a = v then 1 else 0) + (if b = v then 1 else 0))/2 +
      (∑ u, x ⟨i,v⟩ ⟨i,u⟩) = 2 := by
  let z (u : Σ i, W i) : ℝ := if u = ⟨i,v⟩ then 1 else 0
  have h := hz z
  have hmass : (∑ u, externalMass legPort x u * z u) = exterior x (Sigma.mk i) v := by
    simp [z,externalMass_legPort_eq_exterior]
  rw [hmass,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)] at h
  · rw [Fintype.sum_bool,lower_city hA,lower_city hB,ha,hb] at h
    simp [z] at h
    have hs := sum_add_sum_compl (univ.image (Sigma.mk i : W i → Σ j, W j))
      (fun q => x ⟨i,v⟩ q)
    rw [hx.row_sum, sum_image (fun _ _ _ _ h => by cases h; rfl)] at hs
    unfold exterior at h
    linarith
  · intro j _ hij
    refine sum_eq_zero fun k _ => ?_
    have he {C : I × Bool → Σ i, W i} (hC : ∀ p, legPort (C p) = p) : z (C (j,k)) = 0 := by
      apply if_neg
      intro h'
      have h1 := hC (j,k)
      rw [h'] at h1
      exact hij (congrArg Prod.fst h1).symm
    rw [he hA,he hB,zero_add]

end

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
  {W E : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderBot (W i)]
  [∀ i, Fintype (E i)]
  {A B : I × Bool → Σ i, W i} {R : Equiv.Perm (I × Bool)}
  {P : ∀ i, Bool → E i → W i × W i} {x : (Σ i, W i) → (Σ i, W i) → ℝ}

private theorem chain_objective
    (he : ∀ c : (Σ i, W i) → (Σ i, W i) → ℝ, (∀ u v, c u v = c v u) →
        (∑ p, c (A p) (B (R p))) = ∑ u, ∑ v, externalWeight legPort x u v * c u v)
    (hi : ∀ i, ∀ c : W i → W i → ℝ, (∀ u v, c u v = c v u) →
        (∑ b, ∑ e, c (P i b e).1 (P i b e).2) = ∑ u, ∑ v, c u v * x ⟨i,u⟩ ⟨i,v⟩)
    (c : (Σ i, W i) → (Σ i, W i) → ℝ) (hc : ∀ u v, c u v = c v u) :
    objective c x = (∑ e, c (chainEdges R A B P e).1 (chainEdges R A B P e).2) / 2 := by
  have h (i : I) :
      (∑ e : Bool × E i, c ⟨i,(P i e.1 e.2).1⟩ ⟨i,(P i e.1 e.2).2⟩) =
      ∑ u : W i, ∑ v : W i, c ⟨i,u⟩ ⟨i,v⟩ * x ⟨i,u⟩ ⟨i,v⟩ := by
    rw [Fintype.sum_prod_type]
    exact hi i (fun u v => c ⟨i,u⟩ ⟨i,v⟩) (fun u v => hc _ _)
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,← objective_split_blocks]
  simp only [chainEdges,Sum.elim_inl,Sum.elim_inr,he c hc,h,← sum_div,← mul_sum]
  ring

theorem lift_split_rows
    (hx : SubtourFeasible x) (hR : ∀ p, p.1 ≠ (R p).1)
    (hA : ∀ p, legPort (A p) = p) (hB : ∀ p, legPort (B p) = p)
    (hext : ∀ c : (Σ i, W i) → (Σ i, W i) → ℝ, (∀ u v, c u v = c v u) →
        (∑ p, c (A p) (B (R p))) = ∑ u, ∑ v, externalWeight legPort x u v * c u v)
    (t : ∀ i, Bool → W i)
    (ha : ∀ i, A (i,true) = ⟨i,t i false⟩) (hb : ∀ i, B (i,true) = ⟨i,t i true⟩)
    (hn : ∀ i b e, (P i b e).1 ≠ (P i b e).2)
    (hp : ∀ i b, ∀ h : W i → Bool, (∀ e, h (P i b e).1 = h (P i b e).2) → ∀ u v, h u = h v)
    (hd : ∀ i b, ∀ z : W i → ZMod 2,
      (∑ e, (z (P i b e).1 + z (P i b e).2)) = z ⊥ + z (t i b))
    (hi : ∀ i, ∀ c : W i → W i → ℝ, (∀ u v, c u v = c v u) →
        (∑ b, ∑ e, c (P i b e).1 (P i b e).2) = ∑ u, ∑ v, c u v * x ⟨i,u⟩ ⟨i,v⟩)
    {q : ℕ} (hs : SplitCover R q) : WalkBudget x q := by
  have hAf (p) : (A p).1 = p.1 := congrArg Prod.fst (hA p)
  have hBf (p) : (B p).1 = p.1 := congrArg Prod.fst (hB p)
  have hloop (e) : (chainEdges R A B P e).1 ≠ (chainEdges R A B P e).2 := by
    cases e with
    | inl p =>
      change A p ≠ B (R p)
      exact fun h => hR p ((hAf p).symm.trans ((congrArg Sigma.fst h).trans (hBf _)))
    | inr e =>
      simp [chainEdges,hn]
  rw [walk_budget_scale,half_edge_loads hx _ hloop (chain_objective hext hi)]
  obtain ⟨f,he,ho,hc,_,hf⟩ := hs
  have hu (i : I) (b) : ∑ j, upperCount R (f j) i b ≤ 2*q := by
    cases b <;> exact hf _
  choose y hy hyc hye _ using fun i => assign_paths (hp i) (hd i)
    (fun j => upperCount R (f j) i) (hu i) (upper_quota hR he ho i)
  refine ⟨fun j => Sum.elim (f j) (fun e => y e.1 j e.2.1 e.2.2),?_,?_⟩
  · rintro (p|⟨i,b,e⟩)
    · exact hf p
    · exact hy i b e
  · intro j
    exact ⟨paths_even (P := P) hR (lower_city hA) (lower_city hB) t ha hb (f j) (he j)
        (fun i => y i j) (fun i => hye i j),
      paths_connected (P := P) hAf hBf (f j) (hc j) (fun i => y i j) (fun i => hyc i j)⟩

#print axioms lift_split_rows
end
end TightChain
