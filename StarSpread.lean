import StarFloor

/-!
# The two lower split prices on a path

At a turn on a positive pair the smaller of the two other
penalties decreases the price bound on disagreement. The resulting
path bound depends on their difference.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v t : V} {C : V → (E → Bool) → ℝ}
    {w : E → ℝ} {r : Fin 4 → E} {s : Fin 4} {δ : ℝ}
    {e d f : E} {i j : Rest v} {m : V → Fin 3}

namespace PairCharges

variable (P : PairCharges g u C)

omit [Fintype V] in
theorem paired_arm (he : e ∈ star g v) (b : Fin 3) :
    ∃ d ∈ star g v, e ≠ d ∧ ∀ x, Parity g x →
      (x e = x d ↔ x (P.d v 0) = x (P.d v b.succ)) := by
  rw [← P.star_eq] at he ⊢
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have h : ∀ (b : Fin 3) (i : Fin 4), ∃ k : Fin 4, i ≠ k ∧ ∀ a,
      (pattern a i = pattern a k ↔ pattern a 0 = pattern a b.succ) := by
    unfold pattern
    decide
  obtain ⟨k,hk,ha⟩ := h b i
  refine ⟨P.d v k,mem_image_of_mem _ (mem_univ _),(P.inj v).ne hk,fun x hx => ?_⟩
  have hev : Even (∑ i, ((x ∘ P.d v) i).toNat) := by
    have h' := hx v
    rwa [← P.star_eq,sum_image (P.inj v).injOn] at h'
  obtain ⟨c,hc⟩ := state_flip (pattern (cutState (x ∘ P.d v))) (x ∘ P.d v)
    (pattern_even _) hev (pattern_state _)
  have hh := ha (cutState (x ∘ P.d v))
  change (x ∘ P.d v) i = (x ∘ P.d v) k ↔ (x ∘ P.d v) 0 = (x ∘ P.d v) b.succ
  rw [← hc i,← hc k,← hc 0,← hc b.succ]
  cases c <;> simpa using hh

omit [Fintype V] in
theorem split_upper (b : Fin 3) (l : ℝ) (hl : 0 ≤ l) (ha : ∀ k, k ≠ b → P.a v k ≤ -l)
    {x : E → Bool} (hx : Parity g x) :
    C v x ≤ (if x (P.d v 0) = x (P.d v b.succ) then 3 * P.a v b else -3 * l) -
      ∑ k, P.a v k := by
  have hev : Even (∑ i, ((x ∘ P.d v) i).toNat) := by
    have h' := hx v
    rwa [← P.star_eq,sum_image (P.inj v).injOn] at h'
  have hsame (k : Fin 3) : x (P.d v 0) = x (P.d v k.succ) ↔
      cutState (x ∘ P.d v) = 0 ∨ cutState (x ∘ P.d v) = k.succ := state_same _ hev k
  rw [P.read _ _ hx,le_sub_iff_add_le,← sum_add_distrib]
  have he (k : Fin 3) : P.a v k * (2 - 3 * diff (x (P.d v 0)) (x (P.d v k.succ))) +
      P.a v k = if x (P.d v 0) = x (P.d v k.succ) then 3 * P.a v k else 0 := by
    unfold diff
    split <;> ring
  simp only [he,hsame]
  by_cases h0 : cutState (x ∘ P.d v) = 0
  · simp only [h0,true_or,if_true,← mul_sum]
    have hn : (∑ k ∈ univ.erase b, P.a v k) ≤ 0 :=
      sum_nonpos fun k hk => (ha k (mem_erase.mp hk).1).trans (neg_nonpos.mpr hl)
    linarith only [hn,add_sum_erase _ (P.a v) (mem_univ b)]
  obtain ⟨k,hk⟩ := Fin.exists_succ_eq_of_ne_zero h0
  simp only [← hk,Fin.succ_ne_zero,false_or,Fin.succ_inj,sum_ite_eq,mem_univ,if_true]
  split
  · next heq => rw [heq]
  next heq => linarith only [ha k heq]

end PairCharges

#print axioms PairCharges.paired_arm
#print axioms PairCharges.split_upper

omit [Fintype V] in
private theorem PairCharges.lower_pair (P : PairCharges g u C)
    (hm : ∀ a k, k ≠ m a → P.a a k ≤ 0) (a : V) :
    ∃ b c, b ≠ m a ∧ c ≠ m a ∧ b ≠ c ∧
      (∀ k, k ≠ m a → P.a a k ≤ P.a a b) ∧
      P.a a b ≤ 0 ∧ P.a a c ≤ P.a a b ∧
      (∑ k, P.a a k) = P.a a (m a) + P.a a b + P.a a c := by
  let S := univ.erase (m a)
  have hS : S.card = 2 := by simp [S]
  obtain ⟨b,hb,hmax⟩ := exists_max_image S (P.a a) (card_pos.mp (by omega))
  obtain ⟨c,hc⟩ := card_eq_one.mp (show (S.erase b).card = 1 by
    rw [card_erase_of_mem hb,hS])
  obtain ⟨hcb,hcs⟩ := mem_erase.mp (hc ▸ mem_singleton_self _ : c ∈ S.erase b)
  have hb' := (mem_erase.mp hb).1
  refine ⟨b,c,hb',(mem_erase.mp hcs).1,hcb.symm,fun k hk => hmax k (by simp [S,hk]),
    hm a b hb',hmax c hcs,?_⟩
  have hsum := add_sum_erase S (P.a a) hb
  rw [hc,sum_singleton] at hsum
  have hh := add_sum_erase _ (P.a a) (mem_univ (m a))
  change _ + (∑ k ∈ S, P.a a k) = _ at hh
  rw [← hh,← hsum,add_assoc]

variable {n : ℕ} (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card V)
    (hn : Fintype.card V ≤ n + 1) (hg : Quartic g) (h6 : SixCuts g)
    (hf : TestFloor g u r s w (fun y => ∑ a, C a y) δ)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hc : ∀ a, StarPrice (star g a) (C a)) (h0 : C u = fun _ => 0)
    (P : PairCharges g u C) (hm : ∀ a k, k ≠ m a → P.a a k ≤ 0)
include ih h4 hn hg h6 hf hr hi hc h0 P hm

/-- The path test needs no circuit. At each turn only the
difference between the two other coefficients enters the bound. -/
theorem Bypass.spread (h : Bypass g t v e d f i j) (ht : t ≠ u) (hv : v ≠ u)
    (hd : ∀ x, Parity g x → (x e = x d ↔ x (P.d t 0) = x (P.d t (m t).succ)))
    (he : ∀ x, Parity g x → (x e = x f ↔ x (P.d v 0) = x (P.d v (m v).succ))) :
    ∃ b c : V → Fin 3,
      (∀ a, b a ≠ m a ∧ c a ≠ m a ∧ b a ≠ c a ∧ P.a a (c a) ≤ P.a a (b a)) ∧
      δ + min (w d) (w f) ≤ 5 * w e +
        (P.a t (b t) - P.a t (c t)) + (P.a v (b v) - P.a v (c v)) := by
  choose b c hb hcm hbc hmax hneg hle hsum using P.lower_pair hm
  refine ⟨b,c,fun a => ⟨hb a,hcm a,hbc a,hle a⟩,?_⟩
  let S (a : V) := ∑ k, P.a a k
  let Z (j : V → Fin 3) := 3 * P.a t (j t) - S t + (3 * P.a v (j v) - S v)
  have hprice (x) (hx : Parity g x) (hdf : x d = x f) :
      C t x + C v x ≤ if x e = x d then Z m else Z b := by
    have hs (a : V) := P.split_upper (m a) (-P.a a (b a)) (neg_nonneg.mpr (hneg a))
      (by simpa using hmax a) hx
    have ht' := hs t
    have hv' := hs v
    simp only [← hd x hx] at ht'
    simp only [← he x hx,← hdf] at hv'
    split_ifs at ht' hv' ⊢ <;> unfold Z S <;> linarith only [ht',hv']
  have hgap := h.price_gap (u := ⟨u,hv.symm⟩) ht.symm ih h4 hn hg h6 hf hr hi hc h0 hprice
  unfold Z S at hgap
  linarith only [hgap,hsum t,hsum v]

#print axioms Bypass.spread

/-- A cheap interior edge outside a triangle forces a positive
coefficient and a separated pair with a negative coefficient at
one endpoint. The two bounds use the same vertex. -/
theorem ForcedPairs.cheap_edge (h : ForcedPairs g u r w C s) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}
    (heq : ∀ a k, P.a a k ≠ 0 → sep p x (P.d a 0) (P.d a k.succ) = 2/3)
    (hu : e ∉ star g u) (he : 5 * w e < δ)
    (htri : ∀ a, a ≠ (g e).1 → a ≠ (g e).2 →
      (star g (g e).1 ∩ star g a).Nonempty → (star g (g e).2 ∩ star g a).Nonempty → False) :
    ∃ a, e ∈ star g a ∧ 2 * δ ≤ 2 * P.a a (m a) + 9 * w e ∧
      sep p x (P.d a 0) (P.d a (m a).succ) = 2/3 ∧
      ∃ b c, b ≠ m a ∧ c ≠ m a ∧ b ≠ c ∧
        δ + 2 * P.a a c ≤ 5 * w e + 2 * P.a a b ∧
        sep p x (P.d a 0) (P.d a c.succ) = 2/3 := by
  have ht : e ∈ star g (g e).1 := (star_iff hl).mpr (.inl rfl)
  have hv : e ∈ star g (g e).2 := (star_iff hl).mpr (.inr rfl)
  obtain ⟨d,hd,hed,hd'⟩ := P.paired_arm ht (m _)
  obtain ⟨f,hf',hef,hf''⟩ := P.paired_arm hv (m _)
  obtain ⟨i,j,hb⟩ := Bypass.of_arms hl (h6.simple hg h4) hd hf' hed hef (by
    intro a hat hav _ h₁ h₂
    apply htri a hat hav
    · exact ⟨d,mem_inter.mpr ⟨hd,by rcases h₁ with h'|h' <;> simp [star_iff hl,h']⟩⟩
    exact ⟨f,mem_inter.mpr ⟨hf',by rcases h₂ with h'|h' <;> simp [star_iff hl,h']⟩⟩)
  obtain ⟨b,c,hbc,hgap⟩ := hb.spread ih h4 hn hg h6 hf hr hi hc h0 P hm
    (fun h' => hu (h' ▸ ht)) (fun h' => hu (h' ▸ hv)) hd' hf''
  have hn' := le_min (hf.nonneg d) (hf.nonneg f)
  obtain ⟨a,ha,hspread⟩ : ∃ a, e ∈ star g a ∧ δ + 2 * P.a a (c a) ≤ 5 * w e + 2 * P.a a (b a) := by
    by_contra h'
    push_neg at h'
    linarith only [h' _ ht,h' _ hv,hgap,hn']
  obtain ⟨hbm,hcm,hne,_⟩ := hbc a
  have hneg : P.a a (c a) < 0 := by linarith only [hspread,hm _ _ hbm,he]
  have hsum := h.mark_floor hl hf ha hu (l := 0) (fun _ _ _ _ => hf.nonneg _) P (m a) (hm a)
  have hterm : |P.a a (c a)| ≤ ∑ k ∈ univ.erase (m a), |P.a a k| :=
    single_le_sum (f := fun k => |P.a a k|) (fun _ _ => abs_nonneg _) (mem_erase.mpr ⟨hcm,mem_univ _⟩)
  rw [abs_of_neg hneg] at hterm
  have hpos : 2 * δ ≤ 2 * P.a a (m a) + 9 * w e := by
    linarith only [hterm,hsum,hspread,hm _ _ hbm,le_max_right (0 : ℝ) (w e)]
  exact ⟨a,ha,hpos,heq a _ (ne_of_gt (by linarith only [hpos,he,hf.nonneg e])),
    b a,c a,hbm,hcm,hne,hspread,heq a _ hneg.ne⟩

#print axioms ForcedPairs.cheap_edge
end
end RailBridge.Paired
