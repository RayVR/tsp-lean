import PairCore
import MatchedClasses

/-!
# A four-edge cut modulo color exchange

State zero means that all four colors agree. In state `j.succ`,
port zero and port `j.succ` agree and the other two ports have the opposite color.
-/

namespace RailBridge.Paired
open Finset

def cutState (x : Fin 4 → Bool) : Fin 4 :=
  if x 0 = x 1 then if x 0 = x 2 then 0 else 1 else if x 0 = x 2 then 2 else 3

theorem state_same (x : Fin 4 → Bool) (hx : Even (∑ i, (x i).toNat)) (j : Fin 3) :
    (x 0 = x j.succ ↔ cutState x = 0 ∨ cutState x = j.succ) := by
  have hv : ![x 0, x 1, x 2, x 3] = x := by
    funext i
    fin_cases i <;> rfl
  have key : ∀ x0 x1 x2 x3 : Bool,
      Even (∑ i, (![x0, x1, x2, x3] i).toNat) → ∀ j : Fin 3,
      (![x0, x1, x2, x3] 0 = ![x0, x1, x2, x3] j.succ ↔
        cutState ![x0, x1, x2, x3] = 0 ∨ cutState ![x0, x1, x2, x3] = j.succ) := by
    unfold cutState
    decide
  have h := key (x 0) (x 1) (x 2) (x 3)
  rw [hv] at h
  exact h hx j

theorem state_flip (x y : Fin 4 → Bool) (hx : Even (∑ i, (x i).toNat))
    (hy : Even (∑ i, (y i).toNat)) (hs : cutState x = cutState y) :
    ∃ b : Bool, ∀ i, (x i ^^ b) = y i := by
  refine ⟨x 0 ^^ y 0, ?_⟩
  intro i
  have h : x 0 = x i ↔ y 0 = y i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [state_same x hx j, state_same y hy j, hs]
  exact (show ∀ a b c d : Bool, (a = b ↔ c = d) → (b ^^ (a ^^ c)) = d by decide)
    _ _ _ _ h

#print axioms state_same
#print axioms state_flip

end RailBridge.Paired

/-!
# Limit all four probabilities at an open vertex

Each nonconstant state has a mark that gives it mass at most one third.
No two nonconstant states can have total mass above two thirds.
-/

namespace RailBridge.Paired
open Finset

/-- Mix at most two choices of a mark at the root. -/
theorem two_laws (p : Fin 3 → Fin 4 → ℝ)
    (hp : ∀ i j, 0 ≤ p i j)
    (h : ∀ i, ∑ j, p i j = 1)
    (hm : ∀ i, p i 0 + p i i.succ = 1/3)
    (hd : ∀ i j, 1/3 ≤ p i 0 + p i (Fin.succ j)) :
    ∃ (a : Fin 3 → ℝ), (∀ i, 0 ≤ a i) ∧ (∑ i, a i = 1) ∧
      ∀ j, (∑ i, a i * p i j) ≤ 1/3 := by
  have hz (i) : p i 0 ≤ 1/3 := by linarith [hm i, hp i i.succ]
  have pair (i : Fin 3) (j k : Fin 3) (hne : j ≠ k) :
      p i j.succ + p i k.succ ≤ 2/3 := by
    have ht := h i
    rw [Fin.sum_univ_succ, Fin.sum_univ_three] at ht
    fin_cases j <;> fin_cases k <;> first | exact (hne rfl).elim |
      linarith! only [ht, hd i 0, hd i 1, hd i 2]
  by_cases hb : ∀ j : Fin 3, p 0 j.succ ≤ 1/3
  · refine ⟨fun i => if i = 0 then 1 else 0, fun i => by dsimp; split <;> norm_num,
      by simp, fun j => ?_⟩
    simpa using (show p 0 j ≤ 1/3 from Fin.cases (hz 0) hb j)
  obtain ⟨k, hk⟩ := not_forall.mp hb
  have low : p k k.succ ≤ 1/3 := by linarith [hm k, hp k 0]
  have pos : 0 < p 0 k.succ - p k k.succ := by linarith
  let t := (1/3 - p k k.succ) / (p 0 k.succ - p k k.succ)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr low) pos.le
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one pos).mpr (by linarith))
  have he : t * (p 0 k.succ - p k k.succ) = 1/3 - p k k.succ := div_mul_cancel₀ _ pos.ne'
  let a (i : Fin 3) := (if i = 0 then t else 0) + if i = k then 1 - t else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    unfold a
    split_ifs <;> linarith
  · simp [a, sum_add_distrib]
  · intro j
    simp only [a, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    induction j using Fin.cases with
    | zero =>
      linarith only [mul_le_mul_of_nonneg_left (hz 0) ht, mul_le_mul_of_nonneg_left (hz k) hu]
    | succ j =>
      by_cases hj : j = k
      · subst j
        linarith only [he]
      · linarith only [he, mul_le_mul_of_nonneg_left (pair 0 j k hj) ht,
          mul_le_mul_of_nonneg_left (pair k j k hj) hu]

#print axioms two_laws

end RailBridge.Paired

/-!
# A distribution at an open vertex

The graph `g` includes the root `none`. The marks apply at each other vertex.
The graph `a` specifies the rank test. On one side the test uses only internal edges.
On the other side it uses the full graph with the root.
-/

namespace RailBridge.Paired
open Finset

variable {V U E : Type} [DecidableEq V] [Fintype U] [Fintype E]

def Profile (g : E → Option V × Option V) (a : E → U × U) (A B : V → E)
    (e : Fin 4 → E) (p : Fin 4 → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (x : I → E → Bool),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Parity g (x i)) ∧ ColorRank a w x ∧
    (∀ v, sep w x (A v) (B v) = 2/3) ∧
    (∀ v, ∀ d ∈ star g (some v), ∀ f ∈ star g (some v), sep w x d f ≤ 2/3) ∧
    ∀ k, (∑ i, if cutState (x i ∘ e) = k then w i else 0) = p k

variable {g : E → Option V × Option V} {a : E → U × U} {A B : V → E} {e : Fin 4 → E}

private theorem mix_rank {D : Type} [Fintype D] {I : D → Type} [∀ j, Fintype (I j)]
    (w : ∀ j, I j → ℝ) (x : ∀ j, I j → E → Bool) (h : ∀ j, ColorRank a (w j) (x j))
    {c : D → ℝ} (hc : ∀ j, 0 ≤ c j) (ht : ∑ j, c j = 1) :
    ColorRank a (fun i : Σ j, I j => c i.1 * w i.1 i.2)
      (fun i => x i.1 i.2) := by
  intro α _ l f hf hl
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  let M := (((univ.image l).card - 1 : ℕ) : ℝ) * (1/3)
  calc
    _ ≤ ∑ j, c j * M := by
      refine sum_le_sum fun j _ => ?_
      have hr := h j l (fun i => f (⟨j,i.1⟩,i.2))
        (fun i => hf (⟨j,i.1⟩,i.2)) (fun i => hl (⟨j,i.1⟩,i.2))
      rw [Fintype.sum_prod_type] at hr
      simpa only [mul_sum, mul_assoc, M] using mul_le_mul_of_nonneg_left hr (hc j)
    _ = _ := by rw [← sum_mul, ht, one_mul]

/-- A mixture preserves the rank bound and each mark away from the root. -/
theorem Profile.mix {D : Type} [Fintype D] {p : D → Fin 4 → ℝ}
    (h : ∀ j, Profile g a A B e (p j)) {c : D → ℝ}
    (hc : ∀ j, 0 ≤ c j) (ht : ∑ j, c j = 1) :
    Profile g a A B e (fun k => ∑ j, c j * p j k) := by
  choose I t w x hw h1 he hr hm hd hp using h
  let y := fun i : Σ j, I j => x i.1 i.2
  let q := fun i : Σ j, I j => c i.1 * w i.1 i.2
  have hs (u v : E) : sep q y u v = ∑ j, c j * sep (w j) (x j) u v := by
    simp only [sep, rate, Fintype.sum_sigma, q, y, mul_sum, mul_assoc]
  refine ⟨Σ j, I j, inferInstance, q, y, fun i => mul_nonneg (hc _) (hw _ _), ?_,
    fun i => he i.1 i.2, mix_rank w x hr hc ht, ?_, ?_, ?_⟩
  · simp only [q, Fintype.sum_sigma, ← mul_sum, h1, mul_one, ht]
  · intro v
    rw [hs]
    simp only [hm, ← sum_mul, ht, one_mul]
  · intro v d hu f hv
    rw [hs]
    calc
      _ ≤ ∑ j, c j * (2/3) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hd j v d hu f hv) (hc j)
      _ = _ := by rw [← sum_mul, ht, one_mul]
  · intro k
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [← hp j k]
    simp only [q, y, mul_sum, mul_ite, mul_zero]

#print axioms Profile.mix

end RailBridge.Paired

/-!
# Four responses at the root

Each response omits one state and assigns mass one third to each other state.
These responses give each distribution with a maximum state mass of one third.
-/

namespace RailBridge.Paired
open Finset

variable {V U E : Type} [DecidableEq V] [Fintype U] [Fintype E]

noncomputable def omitState (s k : Fin 4) : ℝ := if s = k then 0 else 1/3

/-- The coefficient of response `s` is one minus three times the mass of state `s`. -/
theorem fill_profile {g : E → Option V × Option V} {a : E → U × U}
    {A B : V → E} {e : Fin 4 → E} {p : Fin 4 → ℝ}
    (h : ∀ s, Profile g a A B e (omitState s))
    (ht : ∑ k, p k = 1) (hp : ∀ k, p k ≤ 1/3) : Profile g a A B e p := by
  let c := fun s => 1 - 3 * p s
  have hc : ∀ s, 0 ≤ c s := fun s => by dsimp [c]; linarith [hp s]
  have h1 : ∑ s, c s = 1 := by
    simp only [c, sum_sub_distrib, ← mul_sum, ht, sum_const, card_univ, Fintype.card_fin]
    norm_num
  have hid : (fun k => ∑ s, c s * omitState s k) = p := by
    funext k
    have split (s) : c s * omitState s k = c s * (1/3) - if s = k then c s * (1/3) else 0 := by
      unfold omitState
      split <;> ring
    simp only [split, sum_sub_distrib, ← sum_mul, h1, sum_ite_eq', mem_univ, if_true]
    dsimp only [c]
    ring
  rw [← hid]
  exact Profile.mix h hc h1

#print axioms fill_profile

end RailBridge.Paired

/-!
# Select a distribution at the contracted vertex

For each of the three possible marks at the root, the sum of the masses
of state zero and the marked state is one third.
A mixture can limit each state mass to one third at the root.
-/

namespace RailBridge.Paired
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → Option V × Option V} {A B : V → E} {e : Fin 4 → E}

/-- An enumeration of the four edges of a star. -/
def Ports (g : E → Option V × Option V) (e : Fin 4 → E) : Prop :=
  Function.Injective e ∧ univ.image e = star g none

theorem Ports.even (he : Ports g e) {x : E → Bool} (h : Parity g x) :
    Even (∑ i, ((x ∘ e) i).toNat) := by
  have ht := h none
  rw [← he.2, sum_image he.1.injOn] at ht
  exact ht

variable {I : Type} [Fintype I]

private theorem state_mass (w : I → ℝ) (x : I → E → Bool) (hw : ∑ i, w i = 1)
    (he : Ports g e) (hx : ∀ i, Parity g (x i)) (j : Fin 3) :
    (∑ i, if cutState (x i ∘ e) = 0 then w i else 0) +
      (∑ i, if cutState (x i ∘ e) = j.succ then w i else 0) +
        sep w x (e 0) (e j.succ) = 1 := by
  unfold sep rate
  rw [← sum_add_distrib, ← sum_add_distrib, ← hw]
  refine sum_congr rfl fun i _ => ?_
  have h : (x i (e 0) = x i (e j.succ) ↔
      cutState (x i ∘ e) = 0 ∨ cutState (x i ∘ e) = j.succ) :=
    state_same _ (he.even (hx i)) j
  simp only [diff, h]
  by_cases hz : cutState (x i ∘ e) = 0
  · simp [hz, Ne.symm (Fin.succ_ne_zero j)]
  · by_cases hj : cutState (x i ∘ e) = j.succ <;> simp [hz, hj]

variable [Fintype V]

private theorem root_choice (hm : Marked g) (he : Ports g e)
    (hab : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (i : Fin 3) :
    ∃ p : Fin 4 → ℝ, Profile g g A B e p ∧ (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      p 0 + p i.succ = 1/3 ∧ ∀ j : Fin 3, 1/3 ≤ p 0 + p j.succ := by
  let a : Option V → E := Option.elim' (e 0) A
  let b : Option V → E := Option.elim' (e i.succ) B
  have mem (j) : e j ∈ star g none := by rw [← he.2]; exact mem_image_of_mem e (mem_univ j)
  obtain ⟨J, _, w, x, hw, h1, hx, hr, ht, hd⟩ := hm a b (by
    rintro (_|v)
    · exact ⟨mem _, mem _, he.1.ne (Ne.symm (Fin.succ_ne_zero i))⟩
    · exact hab v)
  let p := fun j => ∑ k, if cutState (x k ∘ e) = j then w k else 0
  refine ⟨p, ⟨J, inferInstance, w, x, hw, h1, hx, hr, fun v => ht (some v),
    fun v => hd (some v), fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact fun j => sum_nonneg fun k _ => by split <;> [exact hw k; exact le_rfl]
  · unfold p
    rw [sum_comm]
    simpa only [sum_ite_eq, mem_univ, if_true] using h1
  · have hm0 : sep w x (e 0) (e i.succ) = 2/3 := ht none
    unfold p
    linarith [state_mass w x h1 he hx i]
  · intro j
    unfold p
    linarith [state_mass w x h1 he hx j, hd none _ (mem 0) _ (mem j.succ)]

/-- The old marks remain exact. No condition on a mark at the root is necessary. -/
theorem Marked.cap (hm : Marked g) (he : Ports g e)
    (hab : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v) :
    ∃ p : Fin 4 → ℝ, Profile g g A B e p ∧ (∑ j, p j = 1) ∧ ∀ j, p j ≤ 1/3 := by
  choose p h hp h1 hmark hd using root_choice hm he hab
  obtain ⟨c,hc,ht,hcap⟩ := two_laws p hp h1 hmark hd
  refine ⟨_, Profile.mix h hc ht, ?_, hcap⟩
  rw [sum_comm]
  simp only [← mul_sum, h1, mul_one, ht]

#print axioms Marked.cap

end RailBridge.Paired

/-!
# Exchange the two colors in selected samples

If the first port has different colors, exchange the colors on one shore.
Parity, separation rates and the sum of the two ranks survive this exchange.
-/

namespace RailBridge.Paired
open Finset

variable {V E I : Type} [Fintype E]

theorem Parity.flip [DecidableEq V] {g : E → V × V} (hg : Quartic g)
    {x : E → Bool} (hx : Parity g x) (b : Bool) :
    Parity g (fun e => x e ^^ b) := by
  cases b
  · simpa using hx
  intro v
  have ht : (∑ e ∈ star g v, (x e ^^ true).toNat) + ∑ e ∈ star g v, (x e).toNat = 4 := by
    rw [← sum_add_distrib]
    have h (a : Bool) : (a ^^ true).toNat + a.toNat = 1 := by cases a <;> rfl
    simp only [h, sum_const, smul_eq_mul, mul_one, hg.degree]
  obtain ⟨k,hk⟩ := hx v
  exact ⟨2 - k, by dsimp only; omega⟩

variable [Fintype I] {p : I → ℝ} {x : I → E → Bool}

omit [Fintype E] in
theorem sep_flip (b : I → Bool) (e f : E) :
    sep p (fun i d => x i d ^^ b i) e f = sep p x e f := by
  unfold sep rate
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  cases x i e <;> cases x i f <;> cases b i <;> rfl

theorem ColorRank.flip [Fintype V] {g : E → V × V} (hr : ColorRank g p x)
    (hp : ∀ i, 0 ≤ p i) (b : I → Bool) :
    ColorRank g p (fun i e => x i e ^^ b i) := by
  have hs (i : I × Bool) :
      color (fun e => x i.1 e ^^ b i.1) i.2 = color (x i.1) (i.2 ^^ b i.1) := by
    ext d
    simp only [color, mem_filter, mem_univ, true_and]
    cases x i.1 d <;> cases b i.1 <;> cases i.2 <;> decide
  unfold ColorRank at *
  simp_rw [hs]
  intro α _ l f hf hl
  refine hr.reindex (q := fun i : I × Bool => p i.1) (by norm_num) (fun i => hp i.1)
    (fun i => (i.1,i.2 ^^ b i.1)) ?_ l f hf hl
  intro d
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  dsimp only
  cases b i <;> simp [add_comm]

#print axioms Parity.flip
#print axioms sep_flip
#print axioms ColorRank.flip

end RailBridge.Paired

/-!
# Align the four ports without a loss of rank

Match samples by their state. If the two colors differ at the first port,
exchange them on the first shore. Then all four ports agree.
-/

namespace RailBridge.Paired
open Finset

variable {V U E I J : Type} [DecidableEq V] [Fintype E] [Fintype U] [Fintype I] [Fintype J]

/-- Parity uses the full graph. The rank test can omit the root. -/
structure OnShore (g : E → Option V × Option V) (a : E → U × U) (A B : V → E)
    (p : I → ℝ) (x : I → E → Bool) : Prop where
  even : ∀ i, Parity g (x i)
  rank : ColorRank a p x
  marked : ∀ v, sep p x (A v) (B v) = 2/3
  bound : ∀ v, ∀ d ∈ star g (some v), ∀ f ∈ star g (some v), sep p x d f ≤ 2/3

variable {g : E → Option V × Option V} {a : E → U × U} {A B : V → E}
  {p : I → ℝ} {x : I → E → Bool}

theorem OnShore.samples (hs : OnShore g a A B p x) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (s : J → I) (ht : ∀ c : I → ℝ, (∑ j, w j * c (s j)) = ∑ i, p i * c i) :
    OnShore g a A B w (x ∘ s) := by
  have hsep (d f) : sep w (x ∘ s) d f = sep p x d f :=
    ht (fun i => diff (x i d) (x i f))
  refine ⟨fun j => hs.even (s j), RankBound.samples hs.rank hw s ht,
    fun v => (hsep _ _).trans (hs.marked v), ?_⟩
  intro v d hd f hf
  rw [hsep]
  exact hs.bound v d hd f hf

theorem OnShore.flip (hs : OnShore g a A B p x) (hg : Quartic g)
    (hp : ∀ i, 0 ≤ p i) (b : I → Bool) :
    OnShore g a A B p (fun i d => x i d ^^ b i) := by
  refine ⟨fun i => (hs.even i).flip hg (b i), ColorRank.flip hs.rank hp b, ?_, ?_⟩
  · intro v
    rw [sep_flip, hs.marked]
  · intro v d hd f hf
    rw [sep_flip]
    exact hs.bound v d hd f hf

variable {R : Type} [Fintype R] [DecidableEq R] [DecidableEq E]
    {h : E → Option R × Option R} {C D : R → E} {e : Fin 4 → E} {m : Fin 4 → ℝ}

/-- Use a common sample space. At each sample the two shores agree on each port. -/
theorem Profile.align (hg : Quartic g) (he : Ports g e) (hf : Ports h e)
    (hl : Profile g a A B e m) (hr : Profile h h C D e m) :
    ∃ (W : Type) (_ : Fintype W) (w : W → ℝ) (X Y : W → E → Bool),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ OnShore g a A B w X ∧ OnShore h h C D w Y ∧
      ∀ i, ∀ d ∈ star g none, X i d = Y i d := by
  obtain ⟨L, _, u, z, hu, h1, hz, hzl, hzm, hzb, hlu⟩ := hl
  obtain ⟨T, _, t, y, ht, _, hy, hyl, hym, hyb, hrt⟩ := hr
  have H : ∀ k, (∑ i, if cutState (z i ∘ e) = k then u i else 0) =
      ∑ j, if cutState (y j ∘ e) = k then t j else 0 :=
    fun k => (hlu k).trans (hrt k).symm
  obtain ⟨W, _, w, i, j, hw, hm, hi, hj⟩ :=
    Join.matched_samples u t hu ht (fun i => cutState (z i ∘ e))
      (fun j => cutState (y j ∘ e)) H (fun _ (_ : Empty) => False)
      (fun _ _ => False) (by simp) (by simp) (fun _ a => a.elim)
  have left : OnShore g a A B u z := ⟨hz,hzl,hzm,hzb⟩
  have right : OnShore h h C D t y := ⟨hy,hyl,hym,hyb⟩
  choose b hb using fun k => state_flip _ _ (he.even (hz (i k))) (hf.even (hy (j k))) (hm k).1
  refine ⟨W, inferInstance, w, _, _, hw, ?_, (left.samples hw i hi).flip hg hw b,
    right.samples hw j hj, ?_⟩
  · simpa [h1] using hi (fun _ => 1)
  · intro k d hd
    rw [← he.2] at hd
    obtain ⟨f,_,rfl⟩ := mem_image.mp hd
    exact hb k f

#print axioms Profile.align

end RailBridge.Paired
