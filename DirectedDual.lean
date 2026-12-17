import BalancedGap
import DirectedWalk
import WireDegree

/-!
Nested child cuts give a dual lower bound for the directed network metric.
-/

namespace DirectedGap

open Finset TSPRealTours

noncomputable section

/-- The cuts in one wire. -/
def WireCut (r : ℕ) : ℕ → Type
  | 0 => Fin r
  | k + 1 => Fin r ⊕ (Fin r × WireCut r k)

instance wireCutFintype (r : ℕ) : (k : ℕ) → Fintype (WireCut r k)
  | 0 => inferInstanceAs (Fintype (Fin r))
  | k + 1 =>
    letI := wireCutFintype r k
    inferInstanceAs (Fintype (Fin r ⊕ (Fin r × WireCut r k)))

instance wireCutDecidableEq (r : ℕ) : (k : ℕ) → DecidableEq (WireCut r k)
  | 0 => inferInstanceAs (DecidableEq (Fin r))
  | k + 1 =>
    letI := wireCutDecidableEq r k
    inferInstanceAs (DecidableEq (Fin r ⊕ (Fin r × WireCut r k)))

/-- Membership in a wire cut. Each outer terminal has color zero for all cuts. -/
def wireSide (r : ℕ) : (k : ℕ) → WireCut r k → Ends (Inside r k) → Bool
  | 0, _, .inl _ => false
  | 0, q, .inr v => decide (v.val = q.val)
  | _ + 1, .inl _, .inl _ => false
  | _ + 1, .inl i, .inr (j, _) => decide (j.val = i.val)
  | _ + 1, .inr _, .inl _ => false
  | k + 1, .inr (i, q), .inr (j, v) => decide (j.val = i.val) && wireSide r k q v

/-- A child cut has the cost of one row arc at its level. -/
def wirePrice (r : ℕ) : (k : ℕ) → WireCut r k → ℕ
  | 0, _ => 1
  | k + 1, .inl _ => r ^ (k + 1)
  | k + 1, .inr (_, q) => wirePrice r k q

private theorem wireSide_terminal (r k : ℕ) (q : WireCut r k) (b : Bool) :
    wireSide r k q (.inl b) = false := by
  cases k <;> cases q <;> rfl

private theorem wireSide_exists (r : ℕ) : ∀ k (q : WireCut r k),
    ∃ v : Inside r k, wireSide r k q (.inr v) = true := by
  intro k
  induction k with
  | zero =>
    intro q
    exact ⟨q,by simp [wireSide]⟩
  | succ k ih =>
    intro q
    rcases q with i | ⟨i,q⟩
    · exact ⟨(i,.inl false),by simp [wireSide]⟩
    · obtain ⟨v,hv⟩ := ih q
      exact ⟨(i,.inr v),by simp [wireSide,hv]⟩

private theorem wirePrice_sum (r : ℕ) : ∀ k,
    ∑ q, wirePrice r k q = (k + 1) * r ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    simp only [WireCut,wireCutFintype]
    simp [wirePrice]
  | succ k ih =>
    simp only [WireCut,wireCutFintype]
    simp only [wirePrice,Fintype.sum_sum_type,Fintype.sum_prod_type,
      sum_const,card_univ,Fintype.card_fin,ih]
    rw [pow_succ]
    ring

/-- One incoming cut records the interior of each recursive wire. -/
def EntryCut (r : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Unit ⊕ (Fin r × EntryCut r k)

instance entryCutFintype (r : ℕ) : (k : ℕ) → Fintype (EntryCut r k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
    letI := entryCutFintype r k
    inferInstanceAs (Fintype (Unit ⊕ (Fin r × EntryCut r k)))

private def entrySide (r : ℕ) : (k : ℕ) → EntryCut r k → Ends (Inside r k) → Bool
  | 0, _, .inl _ => false
  | 0, _, .inr _ => true
  | _ + 1, .inl _, .inl _ => false
  | _ + 1, .inl _, .inr _ => true
  | _ + 1, .inr _, .inl _ => false
  | k + 1, .inr (i,q), .inr (j,v) => decide (j.val = i.val) && entrySide r k q v

private def entryPrice (r : ℕ) : (k : ℕ) → EntryCut r k → ℕ
  | 0, _ => 1
  | k + 1, .inl _ => r^(k+1)
  | k + 1, .inr (_,q) => entryPrice r k q

private theorem entrySide_terminal (r k : ℕ) (q : EntryCut r k) (b : Bool) :
    entrySide r k q (.inl b) = false := by
  cases k <;> cases q <;> rfl

private theorem entrySide_exists (r : ℕ) [NeZero r] : ∀ k (q : EntryCut r k),
    ∃ v : Inside r k, entrySide r k q (.inr v) = true := by
  intro k
  induction k with
  | zero =>
    intro q
    let v : Fin r := ⟨0,Nat.pos_of_neZero r⟩
    exact ⟨v,by cases q; rfl⟩
  | succ k ih =>
    intro q
    rcases q with q | ⟨i,q⟩
    · exact ⟨(0,.inl false),by simp [entrySide]⟩
    · obtain ⟨v,hv⟩ := ih q
      exact ⟨(i,.inr v),by simp [entrySide,hv]⟩

private theorem entryPrice_sum (r : ℕ) : ∀ k,
    ∑ q, entryPrice r k q = (k+1)*r^k := by
  intro k
  induction k with
  | zero => simp [EntryCut,entryCutFintype,entryPrice]
  | succ k ih =>
    simp only [EntryCut,entryCutFintype]
    rw [Fintype.sum_sum_type]
    change r^(k+1) + ∑ p : Fin r × EntryCut r k, entryPrice r k p.2 = _
    rw [Fintype.sum_prod_type]
    simp only [ih,sum_const,card_univ,Fintype.card_fin]
    rw [pow_succ]
    ring

private def entryCharge (r k : ℕ) (u v : Ends (Inside r k)) : ℕ :=
  ∑ q, entryPrice r k q *
    if entrySide r k q u = false ∧ entrySide r k q v = true then 1 else 0

private theorem entryCharge_child {r k : ℕ} (i : Fin r)
    (u v : Ends (Inside r k)) :
    entryCharge r (k+1) (.inr (i,u)) (.inr (i,v)) = entryCharge r k u v := by
  unfold entryCharge
  simp only [EntryCut,entryCutFintype]
  rw [Fintype.sum_sum_type]
  simp only [entryPrice,entrySide,mul_ite,mul_one,mul_zero,Fintype.sum_unique,
    Bool.true_eq_false, false_and,if_false,zero_add,Fintype.sum_prod_type,
    decide_eq_true_eq,decide_eq_false_iff_not,Bool.and_eq_true]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [show i.val ≠ j.val by exact fun h => hji (Fin.ext h.symm)]
  · simp

private theorem entryCharge_outer_outer {r k : ℕ} (b c : Bool) :
    entryCharge r (k+1) (.inl b) (.inl c) = 0 := by
  simp [entryCharge,EntryCut,entryCutFintype,entrySide]

private theorem entryCharge_outer_terminal {r k : ℕ}
    (b c : Bool) (i : Fin r) :
    entryCharge r (k+1) (.inl b) (.inr (i,.inl c)) = r^(k+1) := by
  unfold entryCharge
  simp only [EntryCut,entryCutFintype]
  rw [Fintype.sum_sum_type]
  simp [entryPrice,entrySide,entrySide_terminal,Fintype.sum_prod_type]

private theorem entryCharge_terminal_outer {r k : ℕ}
    (b c : Bool) (i : Fin r) :
    entryCharge r (k+1) (.inr (i,.inl b)) (.inl c) = 0 := by
  unfold entryCharge
  simp only [EntryCut,entryCutFintype]
  rw [Fintype.sum_sum_type]
  simp [entryPrice,entrySide,entrySide_terminal,Fintype.sum_prod_type]

private theorem entryCharge_terminal_terminal {r k : ℕ}
    (b c : Bool) (i j : Fin r) :
    entryCharge r (k+1) (.inr (i,.inl b)) (.inr (j,.inl c)) = 0 := by
  unfold entryCharge
  simp only [EntryCut,entryCutFintype]
  rw [Fintype.sum_sum_type]
  simp [entryPrice,entrySide,entrySide_terminal,Fintype.sum_prod_type]

private def wireCharge (r k : ℕ) (u v : Ends (Inside r k)) : ℕ :=
  ∑ q, wirePrice r k q *
    if wireSide r k q u = true ∧ wireSide r k q v = false then 1 else 0

private theorem singletonCharge {r w : ℕ} (a b : Fin r) :
    (∑ i : Fin r, if a.val = i.val ∧ ¬b.val = i.val then w else 0) ≤ w := by
  rw [sum_eq_single a]
  · split <;> omega
  · intro i _ hia
    rw [if_neg]
    exact fun h => hia (Fin.ext h.1.symm)
  · simp

private theorem singletonMass {r w : ℕ} (a : Fin r) :
    (∑ i : Fin r, if a.val = i.val then w else 0) = w := by
  rw [sum_eq_single a]
  · simp
  · intro i _ hia
    simp [show a.val ≠ i.val by exact fun h => hia (Fin.ext h.symm)]
  · simp

private theorem wireCharge_zero (r : ℕ) (u v : Ends (Inside r 0)) :
    wireCharge r 0 u v ≤ 1 := by
  cases u with
  | inl b => simp [wireCharge,wireSide]
  | inr a =>
    cases v with
    | inl b =>
      simpa [wireCharge,wirePrice,wireSide] using (singletonMass (w := 1) a).le
    | inr b =>
      simpa [wireCharge,wirePrice,wireSide] using singletonCharge (w := 1) a b

private theorem wireCharge_succ_child {r k : ℕ} (i : Fin r)
    (u v : Ends (Inside r k)) :
    wireCharge r (k+1) (.inr (i,u)) (.inr (i,v)) = wireCharge r k u v := by
  unfold wireCharge
  simp only [WireCut,wireCutFintype]
  rw [Fintype.sum_sum_type]
  simp only [wirePrice,wireSide,decide_true,Bool.true_and,mul_ite,mul_one,mul_zero]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not,Bool.and_eq_true]
  rw [show (∑ x : Fin r, if i.val = x.val ∧ ¬i.val = x.val then r^(k+1) else 0) = 0 by
    apply sum_eq_zero
    intro j _
    simp]
  simp only [zero_add,Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [show i.val ≠ j.val by exact fun h => hji (Fin.ext h.symm)]
  · simp

private theorem wireCharge_succ_terminal {r k : ℕ}
    (u v : Ends (Children r (Inside r k)))
    (hu : ∀ i z, u = .inr (i,z) → ∀ q, wireSide r k q z = false) :
    wireCharge r (k+1) u v ≤ r^(k+1) := by
  cases u with
  | inl b =>
    simp only [wireCharge,WireCut,wireCutFintype]
    rw [Fintype.sum_sum_type]
    simp [wireSide]
  | inr iz =>
    rcases iz with ⟨i,z⟩
    have hz := hu i z rfl
    cases v with
    | inl b =>
      unfold wireCharge
      simp only [WireCut,wireCutFintype]
      rw [Fintype.sum_sum_type]
      simp only [wirePrice,wireSide,decide_true,Bool.true_and,mul_ite,mul_one,mul_zero]
      simp only [decide_eq_true_eq,decide_eq_false_iff_not,Bool.and_eq_true]
      simp_rw [hz]
      simp only [Bool.false_eq_true,and_false,if_false,sum_const_zero,add_zero,and_true]
      rw [show (∑ x : Fin r, if i.val = x.val then r^(k+1) else 0) = r^(k+1) from
        singletonMass i]
    | inr jw =>
      rcases jw with ⟨j,w⟩
      unfold wireCharge
      simp only [WireCut,wireCutFintype]
      rw [Fintype.sum_sum_type]
      simp only [wirePrice,wireSide,decide_true,Bool.true_and,mul_ite,mul_one,mul_zero]
      simp only [decide_eq_true_eq,decide_eq_false_iff_not,Bool.and_eq_true]
      have hroot := singletonCharge (w := r^(k+1)) i j
      simp_rw [hz]
      simp only [Bool.false_eq_true,and_false,if_false,sum_const_zero,add_zero]
      simpa using hroot

private theorem wireCharge_triangle (r k : ℕ) (u v w : Ends (Inside r k)) :
    wireCharge r k u w ≤ wireCharge r k u v + wireCharge r k v w := by
  unfold wireCharge
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  cases hu : wireSide r k q u <;> cases hv : wireSide r k q v <;>
    cases hw : wireSide r k q w <;> simp [hu,hv,hw]

private theorem wireCharge_arc {r : ℕ} [NeZero r] : ∀ k (e : Wire r k),
    wireCharge r k (wiring r k e).1 (wiring r k e).2 ≤ weight r k e := by
  intro k
  induction k with
  | zero => exact fun e => wireCharge_zero r _ _
  | succ k ih =>
    intro e
    rcases e with e | ⟨i,e⟩
    · rcases e with ⟨b,j⟩
      cases b
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact wireCharge_succ_terminal _ _ (by simp [wiring,block,rows,orient])
        · exact wireCharge_succ_terminal _ _ (by
            intro i z hz q
            simp [wiring,block,rows,orient,Fin.cons_succ] at hz
            obtain ⟨rfl,rfl⟩ := hz
            exact wireSide_terminal r k q false)
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · exact wireCharge_succ_terminal _ _ (by simp [wiring,block,rows,orient])
        · exact wireCharge_succ_terminal _ _ (by
            intro i z hz q
            simp [wiring,block,rows,orient,Fin.snoc_castSucc] at hz
            obtain ⟨rfl,rfl⟩ := hz
            exact wireSide_terminal r k q true)
    · change wireCharge r (k+1) (.inr (i,(wiring r k e).1))
          (.inr (i,(wiring r k e).2)) ≤ weight r k e
      rw [wireCharge_succ_child]
      exact ih e

private def wireFullCharge (r k : ℕ) (u v : Ends (Inside r k)) : ℕ :=
  wireCharge r k u v + entryCharge r k u v

private def TopEndpoint {r : ℕ} {V : Type} (u : Ends (Fin r × Ends V)) : Prop :=
  ∀ i z, u = .inr (i,z) → ∃ b, z = .inl b

private theorem rows_topEndpoint (r k : ℕ) (e : Step r) :
    TopEndpoint (rows (fun i b => (i, (Sum.inl b : Ends (Inside r k)))) e).1 ∧
      TopEndpoint (rows (fun i b => (i, (Sum.inl b : Ends (Inside r k)))) e).2 := by
  rcases e with ⟨b,j⟩
  cases b
  · constructor
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [TopEndpoint,rows,orient]
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [TopEndpoint,rows,orient]
  · constructor
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [TopEndpoint,rows,orient]
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [TopEndpoint,rows,orient]

private theorem wireCharge_outer {r k : ℕ} (b : Bool) (v : Ends (Inside r (k+1))) :
    wireCharge r (k+1) (.inl b) v = 0 := by
  simp [wireCharge,WireCut,wireCutFintype,wireSide]

private theorem entryCharge_outer_top {r k : ℕ} (b : Bool)
    (v : Ends (Children r (Inside r k))) (hv : TopEndpoint v) :
    entryCharge r (k+1) (.inl b) v ≤ r^(k+1) := by
  cases v with
  | inl c => rw [entryCharge_outer_outer]; positivity
  | inr iz =>
    rcases iz with ⟨i,z⟩
    obtain ⟨c,rfl⟩ := hv i z rfl
    rw [entryCharge_outer_terminal]

private theorem entryCharge_terminal_top {r k : ℕ} (b : Bool) (i : Fin r)
    (v : Ends (Children r (Inside r k))) (hv : TopEndpoint v) :
    entryCharge r (k+1) (.inr (i,.inl b)) v = 0 := by
  cases v with
  | inl c => exact entryCharge_terminal_outer b c i
  | inr jz =>
    rcases jz with ⟨j,z⟩
    obtain ⟨c,rfl⟩ := hv j z rfl
    exact entryCharge_terminal_terminal b c i j

private theorem wireFullCharge_top {r k : ℕ}
    (u v : Ends (Children r (Inside r k)))
    (hu : TopEndpoint u) (hv : TopEndpoint v) :
    wireFullCharge r (k+1) u v ≤ r^(k+1) := by
  cases u with
  | inl b =>
    rw [wireFullCharge,wireCharge_outer]
    simpa using entryCharge_outer_top b v hv
  | inr iz =>
    rcases iz with ⟨i,z⟩
    obtain ⟨b,rfl⟩ := hu i z rfl
    rw [wireFullCharge,entryCharge_terminal_top b i v hv,add_zero]
    exact wireCharge_succ_terminal _ _ (by
      intro j z hz q
      have hz' : z = .inl b := (Prod.mk_inj.mp (Sum.inr.inj hz)).2.symm
      rw [hz']
      exact wireSide_terminal r k q b)

private theorem wireFullCharge_zero (r : ℕ) (u v : Ends (Inside r 0)) :
    wireFullCharge r 0 u v ≤ 1 := by
  cases u with
  | inl b =>
    cases v <;>
      simp [wireFullCharge,entryCharge,EntryCut,entryCutFintype,entryPrice,entrySide,
        wireCharge,WireCut,wireCutFintype,wireSide]
  | inr a =>
    have h := wireCharge_zero r (.inr a) v
    cases v <;>
      simpa [wireFullCharge,entryCharge,EntryCut,entryCutFintype,entryPrice,entrySide]
        using h

private theorem wireFullCharge_arc {r : ℕ} [NeZero r] : ∀ k (e : Wire r k),
    wireFullCharge r k (wiring r k e).1 (wiring r k e).2 ≤ weight r k e := by
  intro k
  induction k with
  | zero => exact fun _ => wireFullCharge_zero r _ _
  | succ k ih =>
    intro e
    rcases e with e | ⟨i,e⟩
    · have htop := rows_topEndpoint r k e
      simpa [wiring,block,weight] using wireFullCharge_top _ _ htop.1 htop.2
    · change wireFullCharge r (k+1) (.inr (i,(wiring r k e).1))
          (.inr (i,(wiring r k e).2)) ≤ weight r k e
      unfold wireFullCharge
      rw [wireCharge_succ_child,entryCharge_child]
      simpa [wireFullCharge] using ih e

/-- The cuts used at the root. -/
abbrev RootCut (r k : ℕ) := Fin r ⊕ (Fin r × WireCut r k)

private def rootSide (r k : ℕ) : RootCut r k → Vertex r k → Bool
  | .inl i, (j,_) => decide (j.val = i.val)
  | .inr (i,q), (j,v) => decide (j.val = i.val) && wireSide r k q v

private def rootPrice (r k : ℕ) : RootCut r k → ℕ
  | .inl _ => r^(k+1)
  | .inr (_,q) => wirePrice r k q

private def rootCharge (r k : ℕ) (u v : Vertex r k) : ℕ :=
  ∑ q, rootPrice r k q *
    if rootSide r k q u = true ∧ rootSide r k q v = false then 1 else 0

abbrev RootEntryCut (r k : ℕ) := Fin r × EntryCut r k

private def rootEntrySide (r k : ℕ) (q : RootEntryCut r k) (v : Vertex r k) : Bool :=
  decide (v.1.val = q.1.val) && entrySide r k q.2 v.2

private def rootEntryPrice (r k : ℕ) (q : RootEntryCut r k) : ℕ :=
  entryPrice r k q.2

private def rootEntryCharge (r k : ℕ) (u v : Vertex r k) : ℕ :=
  ∑ q, rootEntryPrice r k q *
    if rootEntrySide r k q u = false ∧ rootEntrySide r k q v = true then 1 else 0

private def rootFullCharge (r k : ℕ) (u v : Vertex r k) : ℕ :=
  rootCharge r k u v + rootEntryCharge r k u v

private theorem rootPrice_sum (r k : ℕ) :
    ∑ q, rootPrice r k q = (k+2) * r^(k+2) := by
  rw [show (∑ q : RootCut r k, rootPrice r k q) =
    (∑ i : Fin r, r^(k+1)) + ∑ p : Fin r × WireCut r k, wirePrice r k p.2 by
      rw [Fintype.sum_sum_type]
      rfl]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,wirePrice_sum]
  rw [pow_succ]
  ring

private theorem rootEntryPrice_sum (r k : ℕ) :
    ∑ q, rootEntryPrice r k q = (k+1)*r^(k+1) := by
  unfold rootEntryPrice
  rw [Fintype.sum_prod_type]
  simp only [entryPrice_sum,sum_const,card_univ,Fintype.card_fin]
  rw [pow_succ]
  ring

private theorem length_sum_exact (r k : ℕ) :
    ∑ e, length r k e = 2 * ((k+2)*r^(k+2) + (k+1)*r^(k+1)) := by
  unfold length
  rw [Fintype.sum_sum_type]
  change (∑ _ : RingStep r, r^(k+1)) +
    ∑ p : Fin r × Wire r k, weight r k p.2 = _
  rw [show (∑ p : Fin r × Wire r k, weight r k p.2) =
    r * ∑ e, weight r k e by rw [Fintype.sum_prod_type]; simp]
  rw [weight_sum]
  simp only [sum_const,card_univ]
  simp [RingStep,Fintype.card_prod,Fintype.card_bool,pow_succ]
  ring

private theorem rootCharge_triangle (r k : ℕ) (u v w : Vertex r k) :
    rootCharge r k u w ≤ rootCharge r k u v + rootCharge r k v w := by
  unfold rootCharge
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  cases hu : rootSide r k q u <;> cases hv : rootSide r k q v <;>
    cases hw : rootSide r k q w <;> simp [hu,hv,hw]

private theorem rootEntryCharge_triangle (r k : ℕ) (u v w : Vertex r k) :
    rootEntryCharge r k u w ≤ rootEntryCharge r k u v + rootEntryCharge r k v w := by
  unfold rootEntryCharge
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  cases hu : rootEntrySide r k q u <;> cases hv : rootEntrySide r k q v <;>
    cases hw : rootEntrySide r k q w <;> simp [hu,hv,hw]

private theorem rootFullCharge_triangle (r k : ℕ) (u v w : Vertex r k) :
    rootFullCharge r k u w ≤ rootFullCharge r k u v + rootFullCharge r k v w := by
  unfold rootFullCharge
  have h₁ := rootCharge_triangle r k u v w
  have h₂ := rootEntryCharge_triangle r k u v w
  omega

private theorem rootCharge_child {r k : ℕ} (i : Fin r)
    (u v : Ends (Inside r k)) :
    rootCharge r k (i,u) (i,v) = wireCharge r k u v := by
  unfold rootCharge wireCharge
  rw [Fintype.sum_sum_type]
  simp only [rootPrice,rootSide,decide_true,Bool.true_and,mul_ite,mul_one,mul_zero]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not,Bool.and_eq_true]
  rw [show (∑ x : Fin r, if i.val = x.val ∧ ¬i.val = x.val then r^(k+1) else 0) = 0 by
    apply sum_eq_zero
    intro j _
    simp]
  simp only [zero_add,Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [show i.val ≠ j.val by exact fun h => hji (Fin.ext h.symm)]
  · simp

private theorem rootCharge_terminal {r k : ℕ} (i j : Fin r) (b c : Bool) :
    rootCharge r k (i,.inl b) (j,.inl c) ≤ r^(k+1) := by
  unfold rootCharge
  rw [Fintype.sum_sum_type]
  simp only [rootPrice,rootSide,wireSide_terminal,decide_true,Bool.true_and,
    Bool.false_eq_true, and_false,if_false,mul_ite,mul_one,mul_zero]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not,Bool.and_eq_true]
  simp only [Fintype.sum_prod_type,sum_const_zero,add_zero,and_true]
  simpa using singletonCharge (w := r^(k+1)) i j

private theorem rootEntryCharge_child {r k : ℕ} (i : Fin r)
    (u v : Ends (Inside r k)) :
    rootEntryCharge r k (i,u) (i,v) = entryCharge r k u v := by
  unfold rootEntryCharge entryCharge rootEntrySide rootEntryPrice
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · simp
  · intro j _ hji
    simp [show i.val ≠ j.val by exact fun h => hji (Fin.ext h.symm)]
  · simp

private theorem rootEntryCharge_terminal {r k : ℕ} (i j : Fin r) (b c : Bool) :
    rootEntryCharge r k (i,.inl b) (j,.inl c) = 0 := by
  unfold rootEntryCharge rootEntrySide
  simp [entrySide_terminal]

private theorem rootFullCharge_arc {r : ℕ} [NeZero r] (k : ℕ) (e : Arc r k) :
    rootFullCharge r k (network r k e).1 (network r k e).2 ≤ length r k e := by
  rcases e with e | ⟨i,e⟩
  · rcases e with ⟨b,j⟩
    cases b
    · simpa [network,ring,orient,rootFullCharge,rootEntryCharge_terminal,length] using
        rootCharge_terminal (r := r) (k := k) j (j+1) false false
    · simpa [network,ring,orient,rootFullCharge,rootEntryCharge_terminal,length] using
        rootCharge_terminal (r := r) (k := k) (j+1) j true true
  · change rootFullCharge r k (i,(wiring r k e).1) (i,(wiring r k e).2) ≤ weight r k e
    unfold rootFullCharge
    rw [rootCharge_child,rootEntryCharge_child]
    simpa [wireFullCharge] using wireFullCharge_arc k e

private theorem rootFullCharge_route {r : ℕ} [NeZero r] {k : ℕ}
    {u v : Vertex r k} {d : ℕ}
    (h : route (network r k) (length r k) u v d) : rootFullCharge r k u v ≤ d := by
  induction h with
  | refl u => simp [rootFullCharge,rootCharge,rootEntryCharge]
  | edge e => exact rootFullCharge_arc k e
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (rootFullCharge_triangle r k _ _ _).trans (Nat.add_le_add ih₁ ih₂)

private theorem rootSide_nonconstant {r : ℕ} [NeZero r] (hr : 2 ≤ r) (k : ℕ)
    (q : RootCut r k) : ∃ u v, rootSide r k q u ≠ rootSide r k q v := by
  rcases q with i | ⟨i,q⟩
  · obtain ⟨j,hji⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin r) (by simp; omega) i
    have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
    exact ⟨(i,.inl false),(j,.inl false),by simp [rootSide,hval]⟩
  · obtain ⟨v,hv⟩ := wireSide_exists r k q
    exact ⟨(i,.inr v),(i,.inl false),by simp [rootSide,hv,wireSide_terminal]⟩

private theorem rootEntrySide_nonconstant {r : ℕ} [NeZero r] (k : ℕ)
    (q : RootEntryCut r k) : ∃ u v, rootEntrySide r k q u ≠ rootEntrySide r k q v := by
  rcases q with ⟨i,q⟩
  obtain ⟨v,hv⟩ := entrySide_exists r k q
  exact ⟨(i,.inr v),(i,.inl false),by
    simp [rootEntrySide,hv,entrySide_terminal]⟩

private theorem sum_root_outMass {r : ℕ} [NeZero r] (k : ℕ)
    (x : Vertex r k → Vertex r k → ℝ) :
    (∑ q : RootCut r k, (rootPrice r k q : ℝ) *
      (∑ u, ∑ v, if rootSide r k q u = true ∧ rootSide r k q v = false
        then x u v else 0)) =
      ∑ u, ∑ v, (rootCharge r k u v : ℝ) * x u v := by
  unfold rootCharge
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro q _
  by_cases h : rootSide r k q u = true ∧ rootSide r k q v = false
  · simp [h]
  · simp [h]

private theorem sum_root_inMass {r : ℕ} [NeZero r] (k : ℕ)
    (x : Vertex r k → Vertex r k → ℝ) :
    (∑ q : RootEntryCut r k, (rootEntryPrice r k q : ℝ) *
      (∑ u, ∑ v, if rootEntrySide r k q u = false ∧ rootEntrySide r k q v = true
        then x u v else 0)) =
      ∑ u, ∑ v, (rootEntryCharge r k u v : ℝ) * x u v := by
  unfold rootEntryCharge
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro q _
  by_cases h : rootEntrySide r k q u = false ∧ rootEntrySide r k q v = true
  · simp [h]
  · simp [h]

/-- Half the total physical arc length is a lower bound for each balanced point. -/
theorem network_dual {r : ℕ} [NeZero r] (hr : 6 ≤ r) (k : ℕ)
    (c : Vertex r k → Vertex r k → ℝ)
    (hroute : ∀ u v, ∃ d, route (network r k) (length r k) u v d ∧ c u v = d)
    (x : Vertex r k → Vertex r k → ℝ) (hx : ATbal 1 x) :
    (1/2:ℝ) * ∑ e, (length r k e : ℝ) ≤ ∑ u, ∑ v, c u v * x u v := by
  have hcuts : (∑ q : RootCut r k, (rootPrice r k q : ℝ)) ≤
      ∑ q : RootCut r k, (rootPrice r k q : ℝ) *
        (∑ u, ∑ v, if rootSide r k q u = true ∧ rootSide r k q v = false
          then x u v else 0) := by
    apply sum_le_sum
    intro q _
    have hq := hx.outCut (rootSide r k q) (rootSide_nonconstant (by omega) k q)
    nlinarith [show 0 ≤ (rootPrice r k q : ℝ) by positivity]
  rw [sum_root_outMass] at hcuts
  have hentries : (∑ q : RootEntryCut r k, (rootEntryPrice r k q : ℝ)) ≤
      ∑ q : RootEntryCut r k, (rootEntryPrice r k q : ℝ) *
        (∑ u, ∑ v, if rootEntrySide r k q u = false ∧ rootEntrySide r k q v = true
          then x u v else 0) := by
    apply sum_le_sum
    intro q _
    have hq := hx.inCut (rootEntrySide r k q) (rootEntrySide_nonconstant k q)
    nlinarith [show 0 ≤ (rootEntryPrice r k q : ℝ) by positivity]
  rw [sum_root_inMass] at hentries
  have hcharge :
      (∑ q : RootCut r k, (rootPrice r k q : ℝ)) +
          ∑ q : RootEntryCut r k, (rootEntryPrice r k q : ℝ) ≤
        ∑ u, ∑ v, (rootFullCharge r k u v : ℝ) * x u v := by
    have h := add_le_add hcuts hentries
    simpa [rootFullCharge,Nat.cast_add,add_mul,sum_add_distrib] using h
  have hcost : (∑ u, ∑ v, (rootFullCharge r k u v : ℝ) * x u v) ≤
      ∑ u, ∑ v, c u v * x u v := by
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    obtain ⟨d,hd,hcd⟩ := hroute u v
    have hc : (rootFullCharge r k u v : ℝ) ≤ c u v := by
      rw [hcd]
      exact_mod_cast rootFullCharge_route hd
    exact mul_le_mul_of_nonneg_right hc (hx.box u v).1
  calc
    (1/2:ℝ) * ∑ e, (length r k e : ℝ) =
        (∑ q : RootCut r k, (rootPrice r k q : ℝ)) +
          ∑ q : RootEntryCut r k, (rootEntryPrice r k q : ℝ) := by
      rw [← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,
        length_sum_exact,rootPrice_sum,rootEntryPrice_sum]
      push_cast
      ring
    _ ≤ _ := hcharge
    _ ≤ _ := hcost

/-- The half-arc point attains the lower bound. -/
theorem network_dual_attained {r : ℕ} [NeZero r] (hr : 6 ≤ r) (k : ℕ)
    (c : Vertex r k → Vertex r k → ℝ)
    (hroute : ∀ u v, ∃ d, route (network r k) (length r k) u v d ∧ c u v = d)
    (hedge : ∀ e, c (network r k e).1 (network r k e).2 ≤ length r k e) :
    ∃ x, ATbal 1 x ∧
      (∑ u, ∑ v, c u v * x u v) = (1/2:ℝ) * ∑ e, (length r k e : ℝ) := by
  obtain ⟨x,hx,hxcost⟩ := network_half hr k c
  refine ⟨x,hx,le_antisymm ?_ (network_dual hr k c hroute x hx)⟩
  rw [hxcost]
  calc
    (∑ e, c (network r k e).1 (network r k e).2) / 2 ≤
        (∑ e, (length r k e : ℝ)) / 2 := by
      exact div_le_div_of_nonneg_right (sum_le_sum fun e _ => hedge e) (by norm_num)
    _ = _ := by ring

/-- A network tour costs at most two times the value of each balanced point. -/
theorem network_tour_le_balanced {r : ℕ} [NeZero r] (hr : 6 ≤ r) (k : ℕ)
    (c : Vertex r k → Vertex r k → ℝ)
    (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hroute : ∀ u v, ∃ d, route (network r k) (length r k) u v d ∧ c u v = d)
    (hedge : ∀ e, c (network r k e).1 (network r k e).2 ≤ length r k e)
    (x : Vertex r k → Vertex r k → ℝ) (hx : ATbal 1 x) :
    ∃ a l, IsTour a l ∧
      pathCost c a l a ≤ 2 * ∑ u, ∑ v, c u v * x u v := by
  classical
  letI : Nontrivial (Vertex r k) :=
    ⟨⟨(0,.inl false),(0,.inl true),by simp⟩⟩
  letI : Nonempty (Arc r k) := ⟨.inl (false,0)⟩
  have hc_nonneg (u v : Vertex r k) : 0 ≤ c u v := by
    obtain ⟨d,_,hd⟩ := hroute u v
    rw [hd]
    positivity
  obtain ⟨a,l,htour,htourCost⟩ := spanning_tour c h0 hc_nonneg htri
    (network r k) (network_spanning hr k)
  refine ⟨a,l,htour,htourCost.trans ?_⟩
  have hlower := network_dual hr k c hroute x hx
  calc
    (∑ e, c (network r k e).1 (network r k e).2) ≤
        ∑ e, (length r k e : ℝ) := sum_le_sum fun e _ => hedge e
    _ = 2 * ((1/2:ℝ) * ∑ e, (length r k e : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by norm_num)

#print axioms network_dual
#print axioms network_dual_attained
#print axioms network_tour_le_balanced

end

end DirectedGap
