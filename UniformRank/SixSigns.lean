import UniformRank.RootSplit
import UniformRank.Slice

/-! Six signs detect a cut. Two specified interior edges at one vertex
can interact with at most one of the three comparisons at the root. -/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

local notation "𝔽" => ZMod 2

/-- A linear functional that vanishes on flows is a cut. -/
private theorem dual_border (g : E → V × V) (r : V)
    (L : Module.Dual 𝔽 (E → 𝔽)) (hz : ∀ x, Binary.Flow g x → L x = 0) :
    ∃ A : Finset V, r ∉ A ∧ ∀ e, e ∈ border g A ↔ L (Pi.single e 1) ≠ 0 := by
  let N : (E → 𝔽) →ₗ[𝔽] (V → 𝔽) :=
    { toFun := fun q v => ∑ e ∈ star g v, q e
      map_add' := fun x y => by ext v; simp [sum_add_distrib]
      map_smul' := fun c x => by ext v; simp [mul_sum] }
  have hh : L ∈ LinearMap.range N.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    apply hz
    intro f
    rw [← Binary.star_boundary]
    change ∑ v, N x v * f v = 0
    simp [LinearMap.mem_ker.mp hx]
  obtain ⟨φ,hφ⟩ := hh
  let u (v : V) := φ (Pi.single v 1)
  have hu (y : V → 𝔽) : φ y = ∑ v, y v * u v := by
    conv => lhs; rw [← univ_sum_single y,map_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [show (Pi.single v (y v) : V → 𝔽) = y v • Pi.single v (1 : 𝔽) by
      ext i
      by_cases h : i = v <;> simp [Pi.single_apply,h],map_smul,smul_eq_mul]
  have h (e : E) : L (Pi.single e 1) = Binary.diff g u e := by
    rw [← hφ]
    change φ (N (Pi.single e 1)) = _
    rw [hu]
    change ∑ v, (∑ d ∈ star g v, (Pi.single e (1 : 𝔽) : E → 𝔽) d) * u v = _
    rw [Binary.star_boundary]
    simp [Pi.single_apply,ite_mul]
  refine ⟨univ.filter fun v => u v ≠ u r,by simp,fun e => ?_⟩
  rw [mem_border,h,Binary.diff,sub_ne_zero]
  simp only [mem_filter,mem_univ,true_and]
  exact (show ∀ a b c : 𝔽, (¬(a ≠ c ↔ b ≠ c)) ↔ a ≠ b by decide) _ _ _

def signPair (x : E → Bool) (a b : E) : ℝ :=
  shade (x a) * shade (x b)

private theorem shade_bit_add (x y : 𝔽) :
    shade (decide (x+y = 1)) = shade (decide (x = 1)) * shade (decide (y = 1)) := by
  rw [show decide (x+y = 1) = (decide (x = 1) ^^ decide (y = 1)) from
    (show ∀ p q : 𝔽, decide (p+q = 1) = (decide (p = 1) ^^ decide (q = 1)) by decide) x y]
  exact shade_xor _ _

variable {a b c d e f : E}

private theorem six_border (hg : Quartic g) (r : V)
    (h : ∑ i : EvenColors g, signPair i.val c d * signPair i.val a b * signPair i.val e f ≠ 0) :
    ∃ A : Finset V, r ∉ A ∧ ∀ k, k ∈ border g A ↔
      let z : E → 𝔽 := Pi.single k 1
      z c + z d + z a + z b + z e + z f ≠ 0 := by
  let L : Module.Dual 𝔽 (E → 𝔽) :=
    { toFun := fun z => z c + z d + z a + z b + z e + z f
      map_add' := fun x y => by simp only [Pi.add_apply]; abel
      map_smul' := fun p x => by simp [mul_add] }
  refine dual_border g r L ?_
  intro z hz
  let F (x : E → Bool) := signPair x c d * signPair x a b * signPair x e f
  let q (k) := decide (z k = 1)
  have he := EvenColors.sum_change q (parity_of_flow hg hz) F
  have hF (x : E → Bool) : F (fun k => x k ^^ q k) = F x * F q := by
    simp only [F,signPair,shade_xor]
    ring
  simp_rw [hF] at he
  rw [← Finset.sum_mul] at he
  have hq := (mul_eq_left₀ h).mp he
  have hL : shade (decide (L z = 1)) = F q := by
    change shade (decide (z c + z d + z a + z b + z e + z f = 1)) = _
    simp only [shade_bit_add,F,signPair,q]
    ring
  by_contra hn
  have := (show ∀ x : 𝔽, x ≠ 0 → x = 1 by decide) (L z) hn
  rw [this,hq] at hL
  norm_num [shade] at hL

private theorem six_shore (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g)
    {r : V} (hc : c ∈ star g r) (hd : d ∈ star g r) (hcd : c ≠ d)
    (ha : a ∉ star g r) (hb : b ∉ star g r) (he : e ∉ star g r) (hf : f ∉ star g r)
    (h : ∑ i : EvenColors g, signPair i.val c d * signPair i.val a b * signPair i.val e f ≠ 0) :
    ∃ A : Finset V, r ∉ A ∧ (border g A).card ≤ 6 ∧ a ∈ border g A ∧ b ∈ border g A ∧
      star g r ∩ border g A = {c,d} := by
  obtain ⟨A,hr,hA⟩ := six_border hg r h
  have hR : star g r ∩ border g A = {c,d} := by
    ext k
    rw [mem_inter,hA]
    by_cases hk : k ∈ star g r
    · have neq (l : E) (hl : l ∉ star g r) : l ≠ k := fun ht => hl (ht.symm ▸ hk)
      by_cases h₁ : c = k
      · subst k
        simp [Pi.single_apply,hk,hcd.symm,neq a ha,neq b hb,neq e he,neq f hf]
      by_cases h₂ : d = k
      · subst k
        simp [Pi.single_apply,hk,hcd,neq a ha,neq b hb,neq e he,neq f hf]
      simp [Pi.single_apply,h₁,h₂,Ne.symm h₁,Ne.symm h₂,neq a ha,neq b hb,neq e he,neq f hf]
    · simp [hk,show k ≠ c from fun hh => hk (hh.symm ▸ hc),
         show k ≠ d from fun hh => hk (hh.symm ▸ hd)]
  have hsub : border g A ⊆ {c,d,a,b,e,f} := by
    intro k hk
    apply Classical.byContradiction
    intro hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    obtain ⟨hc',hd',ha',hb',he',hf'⟩ := hp
    rw [hA] at hk
    simp [Pi.single_apply,Ne.symm hc',Ne.symm hd',Ne.symm ha',Ne.symm hb',Ne.symm he',Ne.symm hf'] at hk
  have hsmall : ({c,d,a,b,e,f} : Finset E).card ≤ 6 := by
    iterate 5
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hl := six_of_two_contacts hn hg hs hr (by rw [hR,card_pair hcd])
  have eq := eq_of_subset_of_card_le hsub (hsmall.trans hl)
  exact ⟨A,hr,(card_le_card hsub).trans hsmall,by rw [eq]; simp,by rw [eq]; simp,hR⟩

/-- Choose the same comparison at the root for all the interior pairs in the last factor. -/
theorem root_comparison (hn : 4 ≤ Fintype.card V) (hg : Quartic g) (hs : SixCuts g)
    {r v : V} {p : Fin 4 → E} (hp : Function.Injective p) (hp' : univ.image p = star g r)
    (ha : a ∈ star g v) (hb : b ∈ star g v) (hab : a ≠ b)
    (ha' : a ∉ star g r) (hb' : b ∉ star g r) :
    ∃ j : Fin 3, ∀ e ∉ star g r, ∀ f ∉ star g r,
      ∑ i : EvenColors g,
        signPair i.val (p 0) (p j.succ) * signPair i.val a b * signPair i.val e f = 0 := by
  by_contra! h
  have hr (i) : p i ∈ star g r := by rw [← hp']; exact mem_image_of_mem _ (mem_univ i)
  have hu (j : Fin 3) : ∃ A, r ∉ A ∧ (border g A).card ≤ 6 ∧
      a ∈ border g A ∧ b ∈ border g A ∧ star g r ∩ border g A = {p 0,p j.succ} := by
    obtain ⟨e,he,f,hf,h⟩ := h j
    exact six_shore hn hg hs (hr 0) (hr j.succ) (hp.ne (Ne.symm j.succ_ne_zero)) ha' hb' he hf h
  obtain ⟨A,hr₁,hl₁,h₁,h₂,h₃⟩ := hu 0
  obtain ⟨B,hr₂,hl₂,h₄,h₅,h₆⟩ := hu 1
  have he := same_root_split hn hg hs ha hb hab ha' hb'
    (hp.ne (by decide : (0 : Fin 4) ≠ (0 : Fin 3).succ))
    (hp.ne (by decide : (0 : Fin 4) ≠ (1 : Fin 3).succ))
    hr₁ hl₁ h₁ h₂ h₃ hr₂ hl₂ h₄ h₅ h₆
  exact (by decide : (0 : Fin 3).succ ≠ (1 : Fin 3).succ) (hp he)

#print axioms root_comparison

end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

/-- At a neighbor of the root use the opposite pair if necessary. -/
theorem interior_sign_pair (hn : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hs : SixCuts g) {v : V} {a b : E} (ha : a ∈ star g (some v))
    (hb : b ∈ star g (some v)) (hab : a ≠ b) :
    ∃ c d, c ∈ star g (some v) ∧ d ∈ star g (some v) ∧ c ≠ d ∧
      c ∉ star g none ∧ d ∉ star g none ∧
      ∀ x : EvenColors g, signPair x.val a b = signPair x.val c d := by
  by_cases h : a ∉ star g none ∧ b ∉ star g none
  · exact ⟨a,b,ha,hb,hab,h.1,h.2,fun _ => rfl⟩
  obtain ⟨p,hp,ht,rfl,rfl⟩ := order_marks _ (hg.degree _) ha hb hab
  have hv (j) : p j ∈ star g (some v) := ht ▸ mem_image_of_mem p (mem_univ j)
  have hn' (j : Fin 4) (hj : 2 ≤ j) : p j ∉ star g none := by
    intro hx
    have he (k : Fin 4) (hk : k < 2) : p k ∉ star g none := by
      intro hk'
      have hc := hs.simple hg hn (some v) none (by simp)
      have hsub : ({p k,p j} : Finset E) ⊆ star g (some v) ∩ star g none :=
        insert_subset (mem_inter.mpr ⟨hv k,hk'⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv j,hx⟩))
      have hu := (card_le_card hsub).trans hc
      rw [card_pair (hp.ne (ne_of_lt (hk.trans_le hj)))] at hu
      omega
    exact h ⟨he 0 (by decide),he 1 (by decide)⟩
  refine ⟨p 2,p 3,hv 2,hv 3,hp.ne (by decide),hn' _ (by decide),hn' _ (by decide),?_⟩
  intro x
  have he := star_bits_even hp ht x
  rw [Fin.sum_univ_four] at he
  have hbit (a b c d : Bool) (h : Even (a.toNat + b.toNat + c.toNat + d.toNat)) :
      shade a * shade b = shade c * shade d := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [shade,even_iff_two_dvd] at h ⊢
  exact hbit _ _ _ _ he

#print axioms interior_sign_pair

end
end RailBridge.Paired
