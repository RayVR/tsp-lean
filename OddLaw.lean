import OddJoin
import ForkRates
import RootColorings

/-!
# At most one sixth of the stars are monochrome in expectation

The bound holds separately at each nonroot vertex. The root can use
the three splits in equal proportions. It can also use any one split
with probability two thirds and the monochrome state otherwise.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {r : Fin 4 → E}

omit [Fintype V] in
private theorem root_from_zero {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}
    (ht : ∑ i, p i = 1) (hr : Ports g r) (he : ∀ i, Parity g (x i)) (s : Fin 4)
    (hs : ∀ a, a ≠ 0 → sep p x (r 0) (r a) = if a = s then 0 else 2/3) (k : Fin 4) :
    (∑ i, if cutState (x i ∘ r) = k then p i else 0) =
      if s = 0 then omitState 0 k else rootShare s 0 (2/3) 0 k := by
  let n (a : Fin 4) := ∑ i, if cutState (x i ∘ r) = a then p i else 0

  have hn : (∑ a ∈ univ.erase 0, n a) + n 0 = 1 := by
    rw [sum_erase_add _ _ (mem_univ _)]
    unfold n
    rw [sum_comm]
    simpa using ht
  have h (a : Fin 4) (ha : a ≠ 0) :
      n 0 + n a = (1/3) + if a = s then 2/3 else 0 := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
    have he' := state_mass p x ht hr he j
    rw [hs _ ha] at he'
    unfold n
    split_ifs at he' ⊢ <;> linarith only [he']
  have hsum := sum_congr (s₁ := univ.erase (0 : Fin 4)) rfl
    (fun a ha => h a (mem_erase.mp ha).1)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_const,sum_const,card_erase_of_mem
    (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hsum
  have hn0 : n 0 = if s = 0 then 0 else 1/3 := by
    by_cases hs' : s = 0 <;> norm_num [hs'] at hsum hn ⊢ <;> linarith only [hn,hsum]
  change n k = _
  by_cases hk : k = 0
  · by_cases hs' : s = 0
    · simp [hk,hn0,rootShare,omitState,hs']
    simp [hk,hn0,rootShare,omitState,hs',Ne.symm hs']
  specialize h k hk
  by_cases hs' : s = 0
  · norm_num [hs',hk,Ne.symm hk,omitState] at h hn0 ⊢
    linarith only [h,hn0]
  simp [hs',hk,rootShare] at hn0 ⊢
  linarith only [h,hn0]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem odd_sep {q : ℕ} (X : Fin (3*q) → Finset E) (a : ℝ)
    (d e : E) (hne : d ≠ e) :
    sep (fun _ => a) (fun i f => decide (f ∈ X i)) d e =
      a * ((∑ i, if Odd (X i ∩ {d,e}).card then 1 else 0 : ℕ) : ℝ) := by
  simp only [sep,rate,diff,← mul_sum,fun i => mark_count (X i) d e hne,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

/-- Every vertex has its prescribed separation rate. The upper bound
on the monochrome event needs no exceptional set. -/
theorem odd_response (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V))
    {A B : V → E} (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (hr : Ports g r) (s : Fin 4) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (x : I → E → Bool),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Parity g (x i)) ∧
      (∀ v, sep w x (A v) (B v) = 2/3) ∧
      (∀ v, ∀ d ∈ star g (some v), ∀ f ∈ star g (some v), sep w x d f ≤ 2/3) ∧
      (∀ k, (∑ i, if cutState (x i ∘ r) = k then w i else 0) =
        if s = 0 then omitState 0 k else rootShare s 0 (2/3) 0 k) ∧
      (∀ v, (∑ i, if ∀ e ∈ star g (some v), x i e = x i (A v) then w i else 0) ≤ 1/6) ∧
      ∀ e ∉ star g none, 1/3 ≤ sep w x (r 0) e ∧ sep w x (r 0) e ≤ 2/3 := by
  obtain ⟨j,hj,hjs⟩ : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ s := by revert s; decide
  let D : Finset E := {r 0,r s}
  have hd (i) : r i ∈ D ↔ i = 0 ∨ i = s := by simp [D,hr.1.eq_iff]
  have hi (i) : r i ∈ star g none := hr.2 ▸ mem_image_of_mem r (mem_univ i)
  have hD : D ⊆ star g none := by simp [D,insert_subset_iff,hi]
  have hnD : D.Nonempty := ⟨r 0,(hd 0).mpr (.inl rfl)⟩
  have hD' : D.card ≤ 2 := by simpa using card_insert_le (r 0) ({r s} : Finset E)
  let M : Option V → Finset E := Option.elim' {r 0,r j} (fun v => {A v,B v})
  have hm (t : Option V) : M t ⊆ star g t ∧ (M t).card = 2 := by
    rcases t with _|v
    · exact ⟨by simp [M,insert_subset_iff,hi],card_pair (hr.1.ne hj.symm)⟩
    exact ⟨by simp [M,insert_subset_iff,(h v).1,(h v).2.1],card_pair (h v).2.2⟩
  have hx : ¬ M none ⊆ D := fun hs => (show r j ∉ D by simp [hd,hj,hjs])
    (hs (by simp [M]))
  have hy : ¬ star g none \ M none ⊆ D := by
    intro hs
    have hz : star g none \ M none ⊆ D.erase (r 0) := fun e he =>
      mem_erase.mpr ⟨fun k => (mem_sdiff.mp he).2 (k ▸ (by simp [M])),hs he⟩
    have := card_le_card hz
    rw [card_erase_of_mem ((hd 0).mpr (.inl rfl)),card_sdiff (hm none).1,hg.degree,
      (hm none).2] at this
    omega
  obtain ⟨p,hp,ho,hrp,_,_,ht,hodd⟩ := odd_rates hg hl h6 hn hm hD hnD ∅ (by simpa) hx hy
  obtain ⟨q,hq,X,hX,hf,hmk⟩ := spread_rates hg hl h6 hn hm (r := 1) (l := 1)
    (by decide) le_rfl hp (by intro f d F c hbig _; omega) ho ht
  let x (i : Fin (3*q)) (e : E) := decide (e ∈ X i)
  have he (i) : Parity g (x i) := bits_of_even (hX i)
  let a := (3 * (q:ℝ))⁻¹
  let w : Fin (3*q) → ℝ := fun _ => a
  have ha : 0 < a := by unfold a; positivity
  have hw : ∑ i, w i = 1 := by
    simp only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have ha' : a * q = 1/3 := by unfold a; field_simp; ring
  have ha'' : a * ((2*q : ℕ) : ℝ) = 2/3 := by push_cast; linarith only [ha']
  have hzero (i) : x i (r 0) = false := by
    have h0 := hf (r 0)
    rw [hrp _ (hi _),if_pos ((hd 0).mpr (.inl rfl)),mul_zero,sum_eq_zero_iff] at h0
    simpa [x] using h0 i (mem_univ _)
  have hsep (e) : sep w x (r 0) e = (1/3) * p e := by
    have hc (i) : diff (x i (r 0)) (x i e) = ((if e ∈ X i then 1 else 0 : ℕ) : ℝ) := by
      rw [hzero]
      by_cases hh : e ∈ X i <;> simp [x,hh,diff]
    simp only [sep,rate,w,← mul_sum,hc,← Nat.cast_sum,hf,Nat.cast_mul,← mul_assoc,ha']
  refine ⟨_,inferInstance,w,x,fun _ => ha.le,hw,he,fun v => ?_,fun v d hd' f hf' => ?_,
    root_from_zero hw hr he s ?_,fun v => ?_,fun e he' => ?_⟩
  · rw [odd_sep X a _ _ (h v).2.2,← ha'',mul_comm 2 q,← hmk (some v)]
    rfl
  · by_cases hdf : d = f
    · simp [sep,rate,diff,hdf]; norm_num
    have hu := odd_rate_pair hg hX hf (hodd (some v) (by simp)).1 {d,f}
      (by simp [insert_subset_iff,hd',hf']) (card_pair hdf)
    rw [odd_sep X a _ _ hdf,← ha'']
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) ha.le
  · intro k hk
    rw [hsep,hrp _ (hi _)]
    by_cases hks : k = s <;> norm_num [hd,hk,hks]
  · have hc := odd_rate_mono hg hX hf (hm (some v)).1 (hm (some v)).2
      (by rw [hmk,mul_comm]) (hodd (some v) (by simp)).2 (A v)
    have hlu := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc : (_:ℝ) ≤ q) ha.le
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      mul_left_comm a (2:ℝ),mul_sum _ _ a,mul_ite,mul_one,mul_zero] at hlu
    simp only [w,x]
    linarith only [hlu,ha']
  rw [hsep]
  have h1 : (1:ℝ) ≤ p e := by exact_mod_cast ho e fun k => he' (hD k)
  have h2 : (p e : ℝ) ≤ 2 := by exact_mod_cast hp e
  constructor <;> linarith

#print axioms odd_response
end
end RailBridge.Paired
