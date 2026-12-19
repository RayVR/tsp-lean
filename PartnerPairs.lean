import RegularMatching
import Mathlib.GroupTheory.Perm.Basic

/-!
# Partner pairs in bipartite multigraphs

A bipartite multigraph has degree four at `r` and `u`, and degree two at all other vertices.
An edge `e₀` connects `r` and `u`.
For each excluded port `i` at `u`, two different ports at `r` each give a balanced two-coloring of the edges.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- Each of `r` and `u` has two edges of each color.
Each other vertex has one edge of each color.
The ports `pr j` and `pu k` have the same color as `e₀`. -/
def PartnerColoring {X Y E : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]
    (e : E → X × Y) (r : X) (u : Y) (e₀ : E) (pr pu : Fin 3 → E)
    (j k : Fin 3) (c : E → Bool) : Prop :=
  (∀ x b, (univ.filter fun a => (e a).1 = x ∧ c a = b).card = if x = r then 2 else 1) ∧
  (∀ y b, (univ.filter fun a => (e a).2 = y ∧ c a = b).card = if y = u then 2 else 1) ∧
  c (pr j) = c e₀ ∧
  c (pu k) = c e₀

/-- Each port of `r` different from `j` has a color different from `e₀`. -/
theorem PartnerColoring.ne_r {X Y E : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]
    {e : E → X × Y} {r : X} {u : Y} {e₀ : E} {pr pu : Fin 3 → E} {j k : Fin 3} {c : E → Bool}
    (he₀ : e e₀ = (r, u)) (hpr : ∀ t, (e (pr t)).1 = r ∧ pr t ≠ e₀)
    (hpr_inj : Function.Injective pr) (hc : PartnerColoring e r u e₀ pr pu j k c)
    {j' : Fin 3} (hne : j' ≠ j) : c (pr j') ≠ c e₀ := by
  classical
  intro hEq
  let S := univ.filter fun a => (e a).1 = r ∧ c a = c e₀
  have hsub : ({e₀, pr j, pr j'} : Finset E) ⊆ S := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst he₀, rfl⟩
    · exact mem_filter.mpr ⟨mem_univ _, (hpr j).1, hc.2.2.1⟩
    · exact mem_filter.mpr ⟨mem_univ _, (hpr j').1, hEq⟩
  have hcard3 : ({e₀, pr j, pr j'} : Finset E).card = 3 := by
    rw [card_insert_of_not_mem, card_insert_of_not_mem, card_singleton]
    · exact fun h => absurd (mem_singleton.mp h) (fun h' => hne (hpr_inj h'.symm))
    · simp [(hpr j).2.symm, (hpr j').2.symm]
  have hle : 3 ≤ S.card := hcard3 ▸ card_le_card hsub
  have hScard : S.card = 2 := by
    simpa [S] using hc.1 r (c e₀)
  omega

/-- Each port of `u` different from `k` has a color different from `e₀`. -/
theorem PartnerColoring.ne_u {X Y E : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]
    {e : E → X × Y} {r : X} {u : Y} {e₀ : E} {pr pu : Fin 3 → E} {j k : Fin 3} {c : E → Bool}
    (he₀ : e e₀ = (r, u)) (hpu : ∀ t, (e (pu t)).2 = u ∧ pu t ≠ e₀)
    (hpu_inj : Function.Injective pu) (hc : PartnerColoring e r u e₀ pr pu j k c)
    {k' : Fin 3} (hne : k' ≠ k) : c (pu k') ≠ c e₀ := by
  classical
  intro hEq
  let S := univ.filter fun a => (e a).2 = u ∧ c a = c e₀
  have hsub : ({e₀, pu k, pu k'} : Finset E) ⊆ S := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd he₀, rfl⟩
    · exact mem_filter.mpr ⟨mem_univ _, (hpu k).1, hc.2.2.2⟩
    · exact mem_filter.mpr ⟨mem_univ _, (hpu k').1, hEq⟩
  have hcard3 : ({e₀, pu k, pu k'} : Finset E).card = 3 := by
    rw [card_insert_of_not_mem, card_insert_of_not_mem, card_singleton]
    · exact fun h => absurd (mem_singleton.mp h) (fun h' => hne (hpu_inj h'.symm))
    · simp [(hpu k).2.symm, (hpu k').2.symm]
  have hle : 3 ≤ S.card := hcard3 ▸ card_le_card hsub
  have hScard : S.card = 2 := by
    simpa [S] using hc.2.1 u (c e₀)
  omega

section FinHelpers

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨_ | _ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fin3_third (j₁ j₂ : Fin 3) (hne : j₁ ≠ j₂) :
    ∃ j₃ : Fin 3, j₃ ≠ j₁ ∧ j₃ ≠ j₂ ∧ ∀ t : Fin 3, t = j₁ ∨ t = j₂ ∨ t = j₃ := by
  rcases fin3_cases j₁ with rfl | rfl | rfl <;> rcases fin3_cases j₂ with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨2, by decide, by decide, fun t => by rcases fin3_cases t with rfl | rfl | rfl <;> simp⟩
  · exact ⟨1, by decide, by decide, fun t => by rcases fin3_cases t with rfl | rfl | rfl <;> simp⟩
  · exact ⟨2, by decide, by decide, fun t => by rcases fin3_cases t with rfl | rfl | rfl <;> simp⟩
  · exact (hne rfl).elim
  · exact ⟨0, by decide, by decide, fun t => by rcases fin3_cases t with rfl | rfl | rfl <;> simp⟩
  · exact ⟨1, by decide, by decide, fun t => by rcases fin3_cases t with rfl | rfl | rfl <;> simp⟩
  · exact ⟨0, by decide, by decide, fun t => by rcases fin3_cases t with rfl | rfl | rfl <;> simp⟩
  · exact (hne rfl).elim

private lemma fin3_compl_pair (k₃ : Fin 3) :
    ∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ ∀ t : Fin 3, t = k₁ ∨ t = k₂ ∨ t = k₃ := by
  rcases fin3_cases k₃ with rfl | rfl | rfl
  · exact ⟨1, 2, by decide, by decide, by decide,
      fun t => by rcases fin3_cases t with rfl | rfl | rfl <;> simp⟩
  · exact ⟨0, 2, by decide, by decide, by decide,
      fun t => by rcases fin3_cases t with rfl | rfl | rfl <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide,
      fun t => by rcases fin3_cases t with rfl | rfl | rfl <;> simp⟩

private lemma xor_ne_of_ne {a b f : Bool} (h : a ≠ b) : xor a f ≠ xor b f := by
  cases a <;> cases b <;> cases f <;> simp_all

private lemma xor_not_of_ne {a b : Bool} (h : a ≠ b) : xor a (!b) = false := by
  cases a <;> cases b <;> simp_all

private lemma xor_not_self (a : Bool) : xor a (!a) = true := by
  cases a <;> rfl

private lemma xor_self_false (a : Bool) : xor a a = false := by
  cases a <;> rfl

private lemma xor_xor_right (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

end FinHelpers

section InvolutionOrbits

variable {D : Type}

private lemma perm_inv_of_invol (τ : Equiv.Perm D) (hτ : ∀ d, τ (τ d) = d) : τ⁻¹ = τ := by
  ext d
  apply τ.injective
  simp [hτ]

private lemma perm_conj_zpow (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d) (n : ℤ) (d : D) :
    τ₁ (((τ₁ * τ₂) ^ n) d) = ((τ₁ * τ₂) ^ (-n)) (τ₁ d) := by
  have hinv₁ : τ₁⁻¹ = τ₁ := perm_inv_of_invol τ₁ hτ₁
  have hinv₂ : τ₂⁻¹ = τ₂ := perm_inv_of_invol τ₂ hτ₂
  let h := τ₁ * τ₂
  have hconj : τ₁ * h * τ₁ = h⁻¹ := by
    change τ₁ * (τ₁ * τ₂) * τ₁ = (τ₁ * τ₂)⁻¹
    rw [mul_inv_rev, hinv₁, hinv₂]
    ext x
    simp [hτ₁]
  have hconj_inv : τ₁ * h⁻¹ * τ₁ = h := by
    change τ₁ * (τ₁ * τ₂)⁻¹ * τ₁ = τ₁ * τ₂
    rw [mul_inv_rev, hinv₁, hinv₂]
    ext x
    simp [hτ₁]
  have hzpow : ∀ k : ℤ, τ₁ * h ^ k * τ₁ = h ^ (-k) := by
    intro k
    induction k using Int.induction_on with
    | hz =>
      ext x; simp [hτ₁]
    | hp k ih =>
      rw [zpow_add_one, neg_add, zpow_add, zpow_neg_one]
      calc
        τ₁ * (h ^ (k : ℤ) * h) * τ₁
            = (τ₁ * h ^ (k : ℤ) * τ₁) * (τ₁ * h * τ₁) := by
                ext x; simp [hτ₁]
        _ = h ^ (-(k : ℤ)) * h⁻¹ := by rw [ih, hconj]
    | hn k ih =>
      rw [zpow_sub_one, neg_sub, sub_eq_add_neg, add_comm, zpow_add, zpow_one]
      calc
        τ₁ * (h ^ (-(k : ℤ)) * h⁻¹) * τ₁
            = (τ₁ * h ^ (-(k : ℤ)) * τ₁) * (τ₁ * h⁻¹ * τ₁) := by
                ext x; simp [hτ₁]
        _ = h ^ (-(-(k : ℤ))) * h := by rw [ih, hconj_inv]
        _ = h ^ (-( -(k : ℤ))) * h := rfl
  have happ := congrArg (fun g : Equiv.Perm D => g (τ₁ d)) (hzpow n)
  simpa [h, Equiv.Perm.mul_apply, hτ₁] using happ

private lemma port_tau1_zpow (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d)
    {p : D} (hp : τ₂ p = p) (n : ℤ) :
    τ₁ (((τ₁ * τ₂) ^ n) p) = ((τ₁ * τ₂) ^ (1 - n)) p := by
  rw [perm_conj_zpow τ₁ τ₂ hτ₁ hτ₂ n p]
  have h1 : τ₁ p = (τ₁ * τ₂) p := by simp [Equiv.Perm.mul_apply, hp]
  rw [h1, ← Equiv.Perm.mul_apply, ← zpow_add_one]
  congr 2
  omega

private lemma port_zpow_iff (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d)
    {p : D} (hp : τ₂ p = p) (n : ℤ) :
    τ₂ (((τ₁ * τ₂) ^ n) p) = ((τ₁ * τ₂) ^ n) p ↔ ((τ₁ * τ₂) ^ (2 * n)) p = p := by
  let h := τ₁ * τ₂
  change τ₂ ((h ^ n) p) = (h ^ n) p ↔ (h ^ (2 * n)) p = p
  have hstep : τ₂ ((h ^ n) p) = (h ^ n) p ↔ (h ^ (n + 1)) p = (h ^ (1 - n)) p := by
    rw [← τ₁.injective.eq_iff]
    change (h ((h ^ n) p) = τ₁ ((h ^ n) p)) ↔ _
    rw [port_tau1_zpow τ₁ τ₂ hτ₁ hτ₂ hp n]
    have hlhs : h ((h ^ n) p) = (h ^ (n + 1)) p := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 2
      omega
    rw [hlhs]
  rw [hstep]
  constructor
  · intro heq
    have hmul := congrArg (fun d => (h ^ (n - 1)) d) heq
    simp only [← Equiv.Perm.mul_apply, ← zpow_add] at hmul
    have h1 : n - 1 + (n + 1) = 2 * n := by omega
    have h2 : n - 1 + (1 - n) = 0 := by omega
    rw [h1, h2, zpow_zero] at hmul
    exact hmul
  · intro heq
    have hmul := congrArg (fun d => (h ^ (1 - n)) d) heq
    simp only [← Equiv.Perm.mul_apply, ← zpow_add] at hmul
    have h1 : 1 - n + 2 * n = n + 1 := by omega
    rw [h1] at hmul
    exact hmul

variable [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
private lemma exists_pos_pow_eq (h : Equiv.Perm D) (d : D) :
    ∃ n : ℕ, 0 < n ∧ (h ^ n) d = d := by
  have hcard : (univ : Finset D).card < (Finset.range (Fintype.card D + 1)).card := by
    simp
  obtain ⟨a, _, b, _, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun n : ℕ => (h ^ n) d) (fun _ _ => mem_univ _)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    have h1 : (h ^ (b - a)) ((h ^ a) d) = (h ^ b) d := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
    rw [heq] at h1
    have h2 : (h ^ b) ((h ^ (b - a)) d) = (h ^ b) d := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, h1]
    exact (h ^ b).injective h2
  · refine ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
    have h1 : (h ^ (a - b)) ((h ^ b) d) = (h ^ a) d := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
    rw [heq] at h1
    have h2 : (h ^ b) ((h ^ (a - b)) d) = (h ^ b) d := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, h1]
    exact (h ^ b).injective h2

private def permPeriod (h : Equiv.Perm D) (d : D) : ℕ :=
  Nat.find (exists_pos_pow_eq h d)

private lemma permPeriod_pos (h : Equiv.Perm D) (d : D) :
    0 < permPeriod h d :=
  (Nat.find_spec (exists_pos_pow_eq h d)).1

private lemma perm_pow_period (h : Equiv.Perm D) (d : D) :
    (h ^ permPeriod h d) d = d :=
  (Nat.find_spec (exists_pos_pow_eq h d)).2

private lemma perm_pow_mul_period (h : Equiv.Perm D) (d : D) (c : ℕ) :
    (h ^ (permPeriod h d * c)) d = d := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, perm_pow_period, ih]

private lemma perm_pow_mod_period (h : Equiv.Perm D) (d : D) (n : ℕ) :
    (h ^ (n % permPeriod h d)) d = (h ^ n) d := by
  have hdiv : n = n % permPeriod h d + permPeriod h d * (n / permPeriod h d) := by
    rw [Nat.add_comm]
    exact (Nat.div_add_mod n (permPeriod h d)).symm
  conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, perm_pow_mul_period]

private lemma perm_pow_eq_self_iff (h : Equiv.Perm D) (d : D) (n : ℕ) :
    (h ^ n) d = d ↔ permPeriod h d ∣ n := by
  constructor
  · intro heq
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hpos : 0 < n % permPeriod h d := Nat.pos_of_ne_zero hne
    have hlt : n % permPeriod h d < permPeriod h d := Nat.mod_lt n (permPeriod_pos h d)
    have hmod : (h ^ (n % permPeriod h d)) d = d := by rw [perm_pow_mod_period, heq]
    exact Nat.find_min (exists_pos_pow_eq h d) hlt ⟨hpos, hmod⟩
  · rintro ⟨c, rfl⟩
    exact perm_pow_mul_period h d c

private lemma permPeriod_even (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₁_ne : ∀ d, τ₁ d ≠ d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d)
    {p : D} (hp : τ₂ p = p) :
    2 ∣ permPeriod (τ₁ * τ₂) p := by
  let h := τ₁ * τ₂
  set m := permPeriod h p
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hnot
  have hmod : m % 2 = 1 := by omega
  let t : ℕ := m / 2
  have hm : m = 2 * t + 1 := by omega
  have hper : (h ^ (m : ℤ)) p = p := by
    rw [zpow_natCast]
    exact perm_pow_period h p
  have hmul := congrArg (fun d => (h ^ (-(t : ℤ))) d) hper
  simp only [← Equiv.Perm.mul_apply, ← zpow_add] at hmul
  have hexp : -(t : ℤ) + (m : ℤ) = (t : ℤ) + 1 := by omega
  rw [hexp] at hmul
  have hfix : τ₁ ((h ^ ((t : ℤ) + 1)) p) = (h ^ ((t : ℤ) + 1)) p := by
    rw [port_tau1_zpow τ₁ τ₂ hτ₁ hτ₂ hp ((t : ℤ) + 1)]
    have hsub : (1 : ℤ) - ((t : ℤ) + 1) = -(t : ℤ) := by omega
    rw [hsub]
    exact hmul.symm
  exact hτ₁_ne _ hfix

private def hOrbit (h : Equiv.Perm D) (d : D) : Finset D :=
  (Finset.range (permPeriod h d)).image fun n => (h ^ n) d

private lemma mem_hOrbit_iff (h : Equiv.Perm D) (d q : D) :
    q ∈ hOrbit h d ↔ ∃ n : ℕ, (h ^ n) d = q := by
  constructor
  · intro hq
    obtain ⟨n, _, rfl⟩ := mem_image.mp hq
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    have hm : 0 < permPeriod h d := permPeriod_pos h d
    refine mem_image.mpr ⟨n % permPeriod h d,
      mem_range.mpr (Nat.mod_lt n hm), perm_pow_mod_period h d n⟩

private lemma self_mem_hOrbit (h : Equiv.Perm D) (d : D) : d ∈ hOrbit h d :=
  (mem_hOrbit_iff h d d).mpr ⟨0, rfl⟩

private lemma hOrbit_eq_of_mem (h : Equiv.Perm D) {d q : D} (hq : q ∈ hOrbit h d) :
    hOrbit h q = hOrbit h d := by
  obtain ⟨n, rfl⟩ := (mem_hOrbit_iff h d q).mp hq
  ext x
  rw [mem_hOrbit_iff, mem_hOrbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + n, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨k, rfl⟩
    let m := permPeriod h d
    have hm : 0 < m := permPeriod_pos h d
    let j := k + (m - n % m)
    refine ⟨j, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have hdiv : m ∣ (m - n % m) + n := by
      have h1 : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
      have h2 : n % m ≤ m := le_of_lt (Nat.mod_lt n hm)
      refine ⟨n / m + 1, ?_⟩
      rw [Nat.mul_succ]
      omega
    have hmod : (j + n) % m = k % m := by
      have hadd : j + n = k + ((m - n % m) + n) := by omega
      rw [hadd, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdiv, add_zero, Nat.mod_mod]
    rw [← perm_pow_mod_period h d (j + n), hmod, perm_pow_mod_period h d k]

private lemma hOrbit_closed_tau1 (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d)
    {p q : D} (hp : τ₂ p = p) (hq : q ∈ hOrbit (τ₁ * τ₂) p) :
    τ₁ q ∈ hOrbit (τ₁ * τ₂) p := by
  let h := τ₁ * τ₂
  let m := permPeriod h p
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
  have hnlt : n < m := mem_range.mp hn
  rw [mem_hOrbit_iff]
  refine ⟨m + 1 - n, ?_⟩
  have h1 : (h ^ (m + 1 - n)) p = (h ^ ((m + 1 - n : ℕ) : ℤ)) p :=
    congrArg (fun g : Equiv.Perm D => g p) (zpow_natCast h (m + 1 - n)).symm
  rw [h1]
  have hexp : ((m + 1 - n : ℕ) : ℤ) = (1 - (n : ℤ)) + (m : ℤ) := by omega
  rw [hexp, zpow_add, Equiv.Perm.mul_apply]
  have hper : (h ^ (m : ℤ)) p = p := by
    rw [zpow_natCast]
    exact perm_pow_period h p
  rw [hper, ← port_tau1_zpow τ₁ τ₂ hτ₁ hτ₂ hp (n : ℤ), zpow_natCast]

private lemma hOrbit_closed_tau2 (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d)
    {p q : D} (hp : τ₂ p = p) (hq : q ∈ hOrbit (τ₁ * τ₂) p) :
    τ₂ q ∈ hOrbit (τ₁ * τ₂) p := by
  let h := τ₁ * τ₂
  have hh : h q ∈ hOrbit h p := by
    obtain ⟨n, rfl⟩ := (mem_hOrbit_iff h p q).mp hq
    exact (mem_hOrbit_iff h p _).mpr ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have htau := hOrbit_closed_tau1 τ₁ τ₂ hτ₁ hτ₂ hp hh
  simpa [h, Equiv.Perm.mul_apply, hτ₁] using htau

private def portMate (τ₁ τ₂ : Equiv.Perm D) (p : D) : D :=
  ((τ₁ * τ₂) ^ (permPeriod (τ₁ * τ₂) p / 2)) p

private lemma portMate_isPort (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₁_ne : ∀ d, τ₁ d ≠ d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d)
    {p : D} (hp : τ₂ p = p) :
    τ₂ (portMate τ₁ τ₂ p) = portMate τ₁ τ₂ p := by
  let h := τ₁ * τ₂
  set m := permPeriod h p
  obtain ⟨k, hk⟩ := permPeriod_even τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ hp
  have hm_eq : m = 2 * k := hk
  change τ₂ ((h ^ (m / 2)) p) = (h ^ (m / 2)) p
  rw [← zpow_natCast, port_zpow_iff τ₁ τ₂ hτ₁ hτ₂ hp]
  have h2 : (2 : ℤ) * ((m / 2 : ℕ) : ℤ) = (m : ℤ) := by omega
  rw [h2, zpow_natCast]
  exact perm_pow_period h p

private lemma portMate_ne (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₁_ne : ∀ d, τ₁ d ≠ d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d)
    {p : D} (hp : τ₂ p = p) :
    portMate τ₁ τ₂ p ≠ p := by
  let h := τ₁ * τ₂
  set m := permPeriod h p
  have hm : 0 < m := permPeriod_pos h p
  obtain ⟨k, hk⟩ := permPeriod_even τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ hp
  have hm_eq : m = 2 * k := hk
  intro heq
  have hdvd : m ∣ m / 2 := (perm_pow_eq_self_iff h p (m / 2)).mp heq
  have hle : m ≤ m / 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma portMate_mem_hOrbit (τ₁ τ₂ : Equiv.Perm D) (p : D) :
    portMate τ₁ τ₂ p ∈ hOrbit (τ₁ * τ₂) p :=
  (mem_hOrbit_iff (τ₁ * τ₂) p _).mpr ⟨_, rfl⟩

private lemma port_mem_hOrbit_cases (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₁_ne : ∀ d, τ₁ d ≠ d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d)
    {p q : D} (hp : τ₂ p = p) (hq : τ₂ q = q) (hmem : q ∈ hOrbit (τ₁ * τ₂) p) :
    q = p ∨ q = portMate τ₁ τ₂ p := by
  let h := τ₁ * τ₂
  set m := permPeriod h p
  obtain ⟨k, hk⟩ := permPeriod_even τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ hp
  have hm_eq : m = 2 * k := hk
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hmem
  have hnlt : n < m := mem_range.mp hn
  have h2 : (h ^ (2 * n)) p = p := by
    have hq' : τ₂ ((h ^ (n : ℤ)) p) = (h ^ (n : ℤ)) p := by simpa [zpow_natCast] using hq
    have hz := (port_zpow_iff τ₁ τ₂ hτ₁ hτ₂ hp (n : ℤ)).mp hq'
    simpa [← Int.natCast_mul, zpow_natCast] using hz
  have hdvd : m ∣ 2 * n := (perm_pow_eq_self_iff h p (2 * n)).mp h2
  have hk_dvd : k ∣ n := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    rw [hm_eq, mul_assoc] at hc
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc
  obtain ⟨c, hc⟩ := hk_dvd
  have hc_lt : c < 2 := by
    have hmul : k * c < k * 2 := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · left
    simp [hc]
  · right
    have hnk : n = m / 2 := by omega
    simp [portMate, h, m, hnk]

private lemma portMate_invol (τ₁ τ₂ : Equiv.Perm D)
    (hτ₁ : ∀ d, τ₁ (τ₁ d) = d) (hτ₁_ne : ∀ d, τ₁ d ≠ d) (hτ₂ : ∀ d, τ₂ (τ₂ d) = d)
    {p : D} (hp : τ₂ p = p) :
    portMate τ₁ τ₂ (portMate τ₁ τ₂ p) = p := by
  have hq : τ₂ (portMate τ₁ τ₂ p) = portMate τ₁ τ₂ p :=
    portMate_isPort τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ hp
  have hmem : portMate τ₁ τ₂ (portMate τ₁ τ₂ p) ∈ hOrbit (τ₁ * τ₂) p := by
    have h1 := portMate_mem_hOrbit τ₁ τ₂ (portMate τ₁ τ₂ p)
    rwa [hOrbit_eq_of_mem (τ₁ * τ₂) (portMate_mem_hOrbit τ₁ τ₂ p)] at h1
  have hcases := port_mem_hOrbit_cases τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ hp
    (portMate_isPort τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ hq) hmem
  rcases hcases with h1 | h2
  · exact h1
  · exact (portMate_ne τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ hq h2).elim

end InvolutionOrbits

section GraphHelpers

private lemma fiber_eq_insert_image {A E : Type} [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : E → A) (v : A) (e₀ : E) (p : Fin 3 → E)
    (he₀ : f e₀ = v) (hdeg : (univ.filter fun a => f a = v).card = 4)
    (hp : ∀ j, f (p j) = v ∧ p j ≠ e₀) (hp_inj : Function.Injective p) :
    univ.filter (fun a => f a = v) = insert e₀ (univ.image p) := by
  have hsub : insert e₀ (univ.image p) ⊆ univ.filter (fun a => f a = v) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | hmem
    · exact mem_filter.mpr ⟨mem_univ _, he₀⟩
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hmem
      exact mem_filter.mpr ⟨mem_univ _, (hp j).1⟩
  have hnotmem : e₀ ∉ univ.image p := by
    intro hmem
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem
    exact (hp j).2 hj
  have hcard : (insert e₀ (univ.image p)).card = (univ.filter fun a => f a = v).card := by
    rw [card_insert_of_not_mem hnotmem, card_image_of_injective _ hp_inj, card_univ,
      Fintype.card_fin, hdeg]
  exact (eq_of_subset_of_card_le hsub hcard.ge).symm

private lemma split_deg_two {A E : Type} [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : E → A) (v : A) (e₀ : E) (p : Fin 3 → E)
    (he₀ : f e₀ = v)
    (hdeg : ∀ x, (univ.filter fun a => f a = x).card = if x = v then 4 else 2)
    (hp : ∀ j, f (p j) = v ∧ p j ≠ e₀) (hp_inj : Function.Injective p) :
    ∀ x : Option A,
      (univ.filter fun a => (if a = p 1 ∨ a = p 2 then none else some (f a)) = x).card = 2 := by
  intro x
  cases x with
  | none =>
    have hset : (univ.filter fun a =>
        (if a = p 1 ∨ a = p 2 then (none : Option A) else some (f a)) = none) = {p 1, p 2} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      by_cases h : a = p 1 ∨ a = p 2 <;> simp [h]
    rw [hset, card_pair]
    intro h
    exact absurd (hp_inj h) (by decide)
  | some y =>
    by_cases hy : y = v
    · subst hy
      have hfib := fiber_eq_insert_image f y e₀ p he₀ (by simpa using hdeg y) hp hp_inj
      have hset : (univ.filter fun a =>
          (if a = p 1 ∨ a = p 2 then (none : Option A) else some (f a)) = some y) = {e₀, p 0} := by
        ext a
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        by_cases h12 : a = p 1 ∨ a = p 2
        · simp only [if_pos h12, reduceCtorEq, false_iff, not_or]
          rcases h12 with rfl | rfl
          · exact ⟨(hp 1).2, fun h => absurd (hp_inj h) (by decide)⟩
          · exact ⟨(hp 2).2, fun h => absurd (hp_inj h) (by decide)⟩
        · simp only [if_neg h12, Option.some.injEq]
          constructor
          · intro hfa
            have hmem : a ∈ insert e₀ (univ.image p) :=
              hfib ▸ mem_filter.mpr ⟨mem_univ _, hfa⟩
            rcases mem_insert.mp hmem with rfl | himg
            · exact Or.inl rfl
            · obtain ⟨j, _, rfl⟩ := mem_image.mp himg
              rcases fin3_cases j with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact (h12 (Or.inl rfl)).elim
              · exact (h12 (Or.inr rfl)).elim
          · rintro (rfl | rfl)
            · exact he₀
            · exact (hp 0).1
      rw [hset, card_pair (hp 0).2.symm]
    · have hset : (univ.filter fun a =>
          (if a = p 1 ∨ a = p 2 then (none : Option A) else some (f a)) = some y) =
          univ.filter (fun a => f a = y) := by
        ext a
        simp only [mem_filter, mem_univ, true_and]
        by_cases h12 : a = p 1 ∨ a = p 2
        · simp only [if_pos h12, reduceCtorEq, false_iff]
          rcases h12 with rfl | rfl
          · rw [(hp 1).1]; exact Ne.symm hy
          · rw [(hp 2).1]; exact Ne.symm hy
        · simp [h12]
      rw [hset, hdeg y, if_neg hy]

private lemma exists_base_coloring {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    (e : E → X × Y) (r : X) (u : Y) (e₀ : E) (pr pu : Fin 3 → E)
    (he₀ : e e₀ = (r, u))
    (hdegX : ∀ x, (univ.filter fun a => (e a).1 = x).card = if x = r then 4 else 2)
    (hdegY : ∀ y, (univ.filter fun a => (e a).2 = y).card = if y = u then 4 else 2)
    (hpr : ∀ j, (e (pr j)).1 = r ∧ pr j ≠ e₀) (hpr_inj : Function.Injective pr)
    (hpu : ∀ k, (e (pu k)).2 = u ∧ pu k ≠ e₀) (hpu_inj : Function.Injective pu) :
    ∃ c₀ : E → Bool,
      (∀ x ≠ r, ∀ a b, (e a).1 = x → (e b).1 = x → a ≠ b → c₀ a ≠ c₀ b) ∧
      (∀ y ≠ u, ∀ a b, (e a).2 = y → (e b).2 = y → a ≠ b → c₀ a ≠ c₀ b) := by
  let l' : E → Option X := fun a => if a = pr 1 ∨ a = pr 2 then none else some (e a).1
  let r' : E → Option Y := fun a => if a = pu 1 ∨ a = pu 2 then none else some (e a).2
  have hl' := split_deg_two (fun a => (e a).1) r e₀ pr (congrArg Prod.fst he₀) hdegX hpr hpr_inj
  have hr' := split_deg_two (fun a => (e a).2) u e₀ pu (congrArg Prod.snd he₀) hdegY hpu hpu_inj
  obtain ⟨cFin, hcL, hcR⟩ := regular_coloring 2 l' r' hl' hr'
  let c₀ : E → Bool := fun a => decide (cFin a = 0)
  have hfin_eq {a b : E} (h : c₀ a = c₀ b) : cFin a = cFin b := by
    rcases fin2_cases (cFin a) with ha | ha <;> rcases fin2_cases (cFin b) with hb | hb <;>
      simp_all [c₀]
  refine ⟨c₀, ?_, ?_⟩
  · intro x hx a b ha hb hne hcEq
    have hEqFin : cFin a = cFin b := hfin_eq hcEq
    have hla : l' a = some x := by
      have hnot : ¬(a = pr 1 ∨ a = pr 2) := by
        rintro (rfl | rfl)
        · exact hx ((hpr 1).1.symm.trans ha).symm
        · exact hx ((hpr 2).1.symm.trans ha).symm
      simp [l', hnot, ha]
    have hlb : l' b = some x := by
      have hnot : ¬(b = pr 1 ∨ b = pr 2) := by
        rintro (rfl | rfl)
        · exact hx ((hpr 1).1.symm.trans hb).symm
        · exact hx ((hpr 2).1.symm.trans hb).symm
      simp [l', hnot, hb]
    obtain ⟨w, _, huniq⟩ := hcL (some x) (cFin a)
    exact hne ((huniq a ⟨hla, rfl⟩).trans (huniq b ⟨hlb, hEqFin.symm⟩).symm)
  · intro y hy a b ha hb hne hcEq
    have hEqFin : cFin a = cFin b := hfin_eq hcEq
    have hra : r' a = some y := by
      have hnot : ¬(a = pu 1 ∨ a = pu 2) := by
        rintro (rfl | rfl)
        · exact hy ((hpu 1).1.symm.trans ha).symm
        · exact hy ((hpu 2).1.symm.trans ha).symm
      simp [r', hnot, ha]
    have hrb : r' b = some y := by
      have hnot : ¬(b = pu 1 ∨ b = pu 2) := by
        rintro (rfl | rfl)
        · exact hy ((hpu 1).1.symm.trans hb).symm
        · exact hy ((hpu 2).1.symm.trans hb).symm
      simp [r', hnot, hb]
    obtain ⟨w, _, huniq⟩ := hcR (some y) (cFin a)
    exact hne ((huniq a ⟨hra, rfl⟩).trans (huniq b ⟨hrb, hEqFin.symm⟩).symm)

private lemma exists_side_inv {A E : Type} [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : E → A) (v : A) (e₀ : E) (hfe₀ : f e₀ = v)
    (hdeg : ∀ x, (univ.filter fun a => f a = x).card = if x = v then 4 else 2) :
    ∃ inv : { a : E // a ≠ e₀ } → { a : E // a ≠ e₀ },
      (∀ a, f (inv a).1 = f a.1) ∧
      (∀ a, inv (inv a) = a) ∧
      (∀ a, inv a = a ↔ f a.1 = v) ∧
      (∀ a b, f a.1 ≠ v → f b.1 = f a.1 → b = a ∨ b = inv a) := by
  have hother (a : { a : E // a ≠ e₀ }) (hne : f a.1 ≠ v) :
      ∃ b : { a : E // a ≠ e₀ }, b ≠ a ∧ f b.1 = f a.1 ∧
        ∀ c : { a : E // a ≠ e₀ }, f c.1 = f a.1 → c = a ∨ c = b := by
    let S := (univ.filter fun x : E => f x = f a.1).erase a.1
    have hmem : a.1 ∈ univ.filter fun x : E => f x = f a.1 :=
      mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hScard : S.card = 1 := by
      rw [card_erase_of_mem hmem, hdeg (f a.1), if_neg hne]
    obtain ⟨b, hb⟩ := card_eq_one.mp hScard
    have hbmem : b ∈ S := hb ▸ mem_singleton_self b
    obtain ⟨hbne, hbf⟩ := mem_erase.mp hbmem
    have hfb : f b = f a.1 := (mem_filter.mp hbf).2
    have hbne₀ : b ≠ e₀ := fun h => hne (hfb.symm.trans (h ▸ hfe₀))
    refine ⟨⟨b, hbne₀⟩, fun h => hbne (congrArg Subtype.val h), hfb, ?_⟩
    intro c hfc
    by_cases hca : c = a
    · exact Or.inl hca
    · right
      have hcS : c.1 ∈ S := mem_erase.mpr ⟨fun h => hca (Subtype.ext h),
        mem_filter.mpr ⟨mem_univ _, hfc⟩⟩
      rw [hb, mem_singleton] at hcS
      exact Subtype.ext hcS
  let inv : { a : E // a ≠ e₀ } → { a : E // a ≠ e₀ } := fun a =>
    if h : f a.1 = v then a else Classical.choose (hother a h)
  have hf_eq (a : { a : E // a ≠ e₀ }) : f (inv a).1 = f a.1 := by
    by_cases h : f a.1 = v
    · simp [inv, h]
    · simp only [inv, dif_neg h]
      exact (Classical.choose_spec (hother a h)).2.1
  have hfix (a : { a : E // a ≠ e₀ }) : inv a = a ↔ f a.1 = v := by
    by_cases h : f a.1 = v
    · simp [inv, h]
    · simp only [inv, dif_neg h, h, iff_false]
      exact (Classical.choose_spec (hother a h)).1
  have htwo (a b : { a : E // a ≠ e₀ }) (hne : f a.1 ≠ v) (hfb : f b.1 = f a.1) :
      b = a ∨ b = inv a := by
    simp only [inv, dif_neg hne]
    exact (Classical.choose_spec (hother a hne)).2.2 b hfb
  have hinvol (a : { a : E // a ≠ e₀ }) : inv (inv a) = a := by
    by_cases h : f a.1 = v
    · simp [inv, h]
    · have h1 : f (inv a).1 ≠ v := by rw [hf_eq]; exact h
      have h2 : f a.1 = f (inv a).1 := (hf_eq a).symm
      rcases htwo (inv a) a h1 h2 with heq | heq
      · exact ((hfix a).mp heq.symm |> h).elim
      · exact heq.symm
  exact ⟨inv, hf_eq, hinvol, hfix, htwo⟩

private def sgn (b : Bool) : ℤ := if b then 1 else -1

private lemma sum_sgn_eq_ports {A E : Type} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E]
    (f : E → A) (v : A) (e₀ : E) (p : Fin 3 → E)
    (he₀ : f e₀ = v)
    (hdeg : ∀ x, (univ.filter fun a => f a = x).card = if x = v then 4 else 2)
    (hp : ∀ j, f (p j) = v ∧ p j ≠ e₀) (hp_inj : Function.Injective p)
    (inv : { a : E // a ≠ e₀ } → { a : E // a ≠ e₀ })
    (hinv_f : ∀ a, f (inv a).1 = f a.1)
    (hinv_fix : ∀ a, inv a = a ↔ f a.1 = v)
    (hinv_two : ∀ a b, f a.1 ≠ v → f b.1 = f a.1 → b = a ∨ b = inv a)
    (c₀ : E → Bool)
    (hc₀ : ∀ x ≠ v, ∀ a b, f a = x → f b = x → a ≠ b → c₀ a ≠ c₀ b)
    (S : Finset { a : E // a ≠ e₀ })
    (hS : ∀ a ∈ S, inv a ∈ S) :
    ∑ a ∈ S, sgn (c₀ a.1) =
      ∑ j : Fin 3, if (⟨p j, (hp j).2⟩ : { a : E // a ≠ e₀ }) ∈ S then sgn (c₀ (p j)) else 0 := by
  let E' := { a : E // a ≠ e₀ }
  let p' : Fin 3 → E' := fun j => ⟨p j, (hp j).2⟩
  have hp'_inj : Function.Injective p' := fun j₁ j₂ h => hp_inj (congrArg Subtype.val h)
  have hfib := fiber_eq_insert_image f v e₀ p he₀ (by simpa using hdeg v) hp hp_inj
  have hsplit : ∑ a ∈ S, sgn (c₀ a.1) =
      ∑ x : A, ∑ a ∈ S.filter (fun a => f a.1 = x), sgn (c₀ a.1) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun a _ => mem_univ (f a.1))]
  rw [hsplit]
  have hzero (x : A) (hx : x ≠ v) :
      ∑ a ∈ S.filter (fun a => f a.1 = x), sgn (c₀ a.1) = 0 := by
    let Sx := S.filter (fun a => f a.1 = x)
    change ∑ a ∈ Sx, sgn (c₀ a.1) = 0
    by_cases hne : Sx.Nonempty
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨haS, hfa⟩ := mem_filter.mp ha
      have hne_v : f a.1 ≠ v := hfa.symm ▸ hx
      have hinv_ne : inv a ≠ a := fun h => hne_v ((hinv_fix a).mp h)
      have hSx_eq : Sx = {a, inv a} := by
        ext b
        simp only [Sx, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, hfb⟩
          exact hinv_two a b hne_v (hfb.trans hfa.symm)
        · rintro (rfl | rfl)
          · exact ⟨haS, hfa⟩
          · exact ⟨hS a haS, (hinv_f a).trans hfa⟩
      rw [hSx_eq, sum_pair hinv_ne.symm]
      have hcol : c₀ a.1 ≠ c₀ (inv a).1 :=
        hc₀ x hx a.1 (inv a).1 hfa ((hinv_f a).trans hfa) (fun h => hinv_ne (Subtype.ext h.symm))
      cases h1 : c₀ a.1 <;> cases h2 : c₀ (inv a).1 <;> simp [sgn, h1, h2] at hcol ⊢
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
  rw [Finset.sum_eq_single v (fun x _ hx => hzero x hx) (fun hv => (hv (mem_univ v)).elim)]
  have hSr : S.filter (fun a => f a.1 = v) = (univ.filter fun j : Fin 3 => p' j ∈ S).image p' := by
    ext a
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨haS, hfa⟩
      have hmem : a.1 ∈ insert e₀ (univ.image p) := hfib ▸ mem_filter.mpr ⟨mem_univ _, hfa⟩
      rcases mem_insert.mp hmem with h0 | himg
      · exact (a.2 h0).elim
      · obtain ⟨j, _, hj⟩ := mem_image.mp himg
        have hpeq : p' j = a := Subtype.ext hj
        exact ⟨j, hpeq.symm ▸ haS, hpeq⟩
    · rintro ⟨j, hjS, rfl⟩
      exact ⟨hjS, (hp j).1⟩
  rw [hSr, sum_image (fun _ _ _ _ h => hp'_inj h), sum_filter]

private lemma card_deg4_color {A E : Type} [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : E → A) (v : A) (e₀ : E) (p : Fin 3 → E)
    (he₀ : f e₀ = v) (hdeg : (univ.filter fun a => f a = v).card = 4)
    (hp : ∀ t, f (p t) = v ∧ p t ≠ e₀) (hp_inj : Function.Injective p)
    (c : E → Bool) (hc₀ : c e₀ = true) (j : Fin 3)
    (hcp : ∀ t : Fin 3, c (p t) = decide (t = j)) :
    ∀ b : Bool, (univ.filter fun a => f a = v ∧ c a = b).card = 2 := by
  have hfib := fiber_eq_insert_image f v e₀ p he₀ hdeg hp hp_inj
  intro b
  cases b with
  | true =>
    have hset : (univ.filter fun a => f a = v ∧ c a = true) = {e₀, p j} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hfa, hca⟩
        have hmem : a ∈ insert e₀ (univ.image p) := hfib ▸ mem_filter.mpr ⟨mem_univ _, hfa⟩
        rcases mem_insert.mp hmem with rfl | himg
        · exact Or.inl rfl
        · obtain ⟨t, _, rfl⟩ := mem_image.mp himg
          rw [hcp t, decide_eq_true_eq] at hca
          exact Or.inr (congrArg p hca)
      · rintro (rfl | rfl)
        · exact ⟨he₀, hc₀⟩
        · exact ⟨(hp j).1, by simp [hcp]⟩
    rw [hset, card_pair (hp j).2.symm]
  | false =>
    have hset : (univ.filter fun a => f a = v ∧ c a = false) = (univ.erase j).image p := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase]
      constructor
      · rintro ⟨hfa, hca⟩
        have hmem : a ∈ insert e₀ (univ.image p) := hfib ▸ mem_filter.mpr ⟨mem_univ _, hfa⟩
        rcases mem_insert.mp hmem with rfl | himg
        · rw [hc₀] at hca; exact Bool.noConfusion hca
        · obtain ⟨t, _, rfl⟩ := mem_image.mp himg
          rw [hcp t, decide_eq_false_iff_not] at hca
          exact ⟨t, ⟨hca, trivial⟩, rfl⟩
      · rintro ⟨t, ⟨htne, _⟩, rfl⟩
        exact ⟨(hp t).1, by simp [hcp, htne]⟩
    rw [hset, card_image_of_injective _ hp_inj, card_erase_of_mem (mem_univ j), card_univ,
      Fintype.card_fin]

private lemma card_deg2_color {A E : Type} [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : E → A) (v : A) (e₀ : E) (hfe₀ : f e₀ = v)
    (inv : { a : E // a ≠ e₀ } → { a : E // a ≠ e₀ })
    (hinv_f : ∀ a, f (inv a).1 = f a.1)
    (hinv_two : ∀ a b, f a.1 ≠ v → f b.1 = f a.1 → b = a ∨ b = inv a)
    (hdeg : ∀ x, (univ.filter fun a => f a = x).card = if x = v then 4 else 2)
    (c : E → Bool)
    (hc_opp : ∀ a : { a : E // a ≠ e₀ }, f a.1 ≠ v → c (inv a).1 ≠ c a.1)
    {x : A} (hx : x ≠ v) (b : Bool) :
    (univ.filter fun a => f a = x ∧ c a = b).card = 1 := by
  have hpos : 0 < (univ.filter fun a => f a = x).card := by
    rw [hdeg x, if_neg hx]
    omega
  obtain ⟨a₀, ha₀⟩ := card_pos.mp hpos
  have hfa₀ : f a₀ = x := (mem_filter.mp ha₀).2
  have ha₀_ne : a₀ ≠ e₀ := fun h => hx (hfa₀.symm.trans (h ▸ hfe₀))
  let a : { a : E // a ≠ e₀ } := ⟨a₀, ha₀_ne⟩
  have hne_v : f a.1 ≠ v := hfa₀.symm ▸ hx
  have hpair : univ.filter (fun z => f z = x) = {a.1, (inv a).1} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hfz
      have hzne : z ≠ e₀ := fun h => hx (hfz.symm.trans (h ▸ hfe₀))
      have h2 := hinv_two a ⟨z, hzne⟩ hne_v (hfz.trans hfa₀.symm)
      rcases h2 with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h1)
    · rintro (rfl | rfl)
      · exact hfa₀
      · exact (hinv_f a).trans hfa₀
  have hopp := hc_opp a hne_v
  by_cases hcb : c a.1 = b
  · have hcb' : c (inv a).1 ≠ b := hcb ▸ hopp
    have hset : (univ.filter fun z => f z = x ∧ c z = b) = {a.1} := by
      ext z
      have hmem : f z = x ↔ z = a.1 ∨ z = (inv a).1 := by
        have := Finset.ext_iff.mp hpair z
        simpa using this
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hmem]
      constructor
      · rintro ⟨rfl | rfl, hcz⟩
        · rfl
        · exact (hcb' hcz).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hcb⟩
    rw [hset, card_singleton]
  · have hcb' : c (inv a).1 = b := by
      cases h1 : c a.1 <;> cases h2 : c (inv a).1 <;> cases b <;> simp_all
    have hset : (univ.filter fun z => f z = x ∧ c z = b) = {(inv a).1} := by
      ext z
      have hmem : f z = x ↔ z = a.1 ∨ z = (inv a).1 := by
        have := Finset.ext_iff.mp hpair z
        simpa using this
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hmem]
      constructor
      · rintro ⟨rfl | rfl, hcz⟩
        · exact (hcb hcz).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hcb'⟩
    rw [hset, card_singleton]

private lemma build_partner_coloring {X Y E : Type} [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    (e : E → X × Y) (r : X) (u : Y) (e₀ : E) (pr pu : Fin 3 → E)
    (he₀ : e e₀ = (r, u))
    (hdegX : ∀ x, (univ.filter fun a => (e a).1 = x).card = if x = r then 4 else 2)
    (hdegY : ∀ y, (univ.filter fun a => (e a).2 = y).card = if y = u then 4 else 2)
    (hpr : ∀ j, (e (pr j)).1 = r ∧ pr j ≠ e₀) (hpr_inj : Function.Injective pr)
    (hpu : ∀ k, (e (pu k)).2 = u ∧ pu k ≠ e₀) (hpu_inj : Function.Injective pu)
    (c₀ : E → Bool)
    (hc₀X : ∀ x ≠ r, ∀ a b, (e a).1 = x → (e b).1 = x → a ≠ b → c₀ a ≠ c₀ b)
    (hc₀Y : ∀ y ≠ u, ∀ a b, (e a).2 = y → (e b).2 = y → a ≠ b → c₀ a ≠ c₀ b)
    (α β : { a : E // a ≠ e₀ } → { a : E // a ≠ e₀ })
    (hα_f : ∀ a, (e (α a).1).1 = (e a.1).1)
    (hα_fix : ∀ a, α a = a ↔ (e a.1).1 = r)
    (hα_two : ∀ a b, (e a.1).1 ≠ r → (e b.1).1 = (e a.1).1 → b = a ∨ b = α a)
    (hβ_f : ∀ a, (e (β a).1).2 = (e a.1).2)
    (hβ_fix : ∀ a, β a = a ↔ (e a.1).2 = u)
    (hβ_two : ∀ a b, (e a.1).2 ≠ u → (e b.1).2 = (e a.1).2 → b = a ∨ b = β a)
    (flip : { a : E // a ≠ e₀ } → Bool)
    (hflip_α : ∀ a, flip (α a) = flip a) (hflip_β : ∀ a, flip (β a) = flip a)
    (j k : Fin 3)
    (hr_ports : ∀ t : Fin 3, xor (c₀ (pr t)) (flip ⟨pr t, (hpr t).2⟩) = decide (t = j))
    (hu_ports : ∀ t : Fin 3, xor (c₀ (pu t)) (flip ⟨pu t, (hpu t).2⟩) = decide (t = k)) :
    ∃ c : E → Bool, PartnerColoring e r u e₀ pr pu j k c := by
  let c : E → Bool := fun a => if h : a = e₀ then true else xor (c₀ a) (flip ⟨a, h⟩)
  have hc_e₀ : c e₀ = true := by simp only [c, dif_pos rfl]
  have hc_pr (t : Fin 3) : c (pr t) = decide (t = j) := by
    simp only [c, dif_neg (hpr t).2]
    exact hr_ports t
  have hc_pu (t : Fin 3) : c (pu t) = decide (t = k) := by
    simp only [c, dif_neg (hpu t).2]
    exact hu_ports t
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro x b
    by_cases hx : x = r
    · subst hx
      rw [if_pos rfl]
      exact card_deg4_color (fun a => (e a).1) x e₀ pr (congrArg Prod.fst he₀)
        (by simpa using hdegX x) hpr hpr_inj c hc_e₀ j hc_pr b
    · rw [if_neg hx]
      refine card_deg2_color (fun a => (e a).1) r e₀ (congrArg Prod.fst he₀)
        α hα_f hα_two hdegX c ?_ hx b
      intro a hne
      simp only [c, dif_neg a.2, dif_neg (α a).2, hflip_α a]
      have hinv_ne : (α a).1 ≠ a.1 := fun h => hne ((hα_fix a).mp (Subtype.ext h))
      exact xor_ne_of_ne (hc₀X (e a.1).1 hne (α a).1 a.1 (hα_f a) rfl hinv_ne)
  · intro y b
    by_cases hy : y = u
    · subst hy
      rw [if_pos rfl]
      exact card_deg4_color (fun a => (e a).2) y e₀ pu (congrArg Prod.snd he₀)
        (by simpa using hdegY y) hpu hpu_inj c hc_e₀ k hc_pu b
    · rw [if_neg hy]
      refine card_deg2_color (fun a => (e a).2) u e₀ (congrArg Prod.snd he₀)
        β hβ_f hβ_two hdegY c ?_ hy b
      intro a hne
      simp only [c, dif_neg a.2, dif_neg (β a).2, hflip_β a]
      have hinv_ne : (β a).1 ≠ a.1 := fun h => hne ((hβ_fix a).mp (Subtype.ext h))
      exact xor_ne_of_ne (hc₀Y (e a.1).2 hne (β a).1 a.1 (hβ_f a) rfl hinv_ne)
  · rw [hc_pr j, hc_e₀, decide_eq_true_eq]
  · rw [hc_pu k, hc_e₀, decide_eq_true_eq]

end GraphHelpers

/-- A bipartite multigraph has degree four at `r` and `u`, and degree two at all other vertices.
An edge `e₀` connects `r` and `u`.
For each excluded port `i` at `u`, two different ports at `r` each have a `PartnerColoring`.
Each `PartnerColoring` uses a port at `u` different from `i`. -/
theorem exists_two_partner_pairs
    {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] [DecidableEq X] [DecidableEq Y]
    (e : E → X × Y) (r : X) (u : Y) (e₀ : E) (pr pu : Fin 3 → E)
    (he₀ : e e₀ = (r, u))
    (hdegX : ∀ x, (univ.filter fun a => (e a).1 = x).card = if x = r then 4 else 2)
    (hdegY : ∀ y, (univ.filter fun a => (e a).2 = y).card = if y = u then 4 else 2)
    (hpr : ∀ j, (e (pr j)).1 = r ∧ pr j ≠ e₀)
    (hpr_inj : Function.Injective pr)
    (hpu : ∀ k, (e (pu k)).2 = u ∧ pu k ≠ e₀)
    (hpu_inj : Function.Injective pu)
    (i : Fin 3) :
    ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
      (∃ k₁ : Fin 3, k₁ ≠ i ∧ ∃ c, PartnerColoring e r u e₀ pr pu j₁ k₁ c) ∧
      (∃ k₂ : Fin 3, k₂ ≠ i ∧ ∃ c, PartnerColoring e r u e₀ pr pu j₂ k₂ c) := by
  classical
  obtain ⟨c₀, hc₀X, hc₀Y⟩ :=
    exists_base_coloring e r u e₀ pr pu he₀ hdegX hdegY hpr hpr_inj hpu hpu_inj
  let E' := { a : E // a ≠ e₀ }
  let pr' : Fin 3 → E' := fun j => ⟨pr j, (hpr j).2⟩
  let pu' : Fin 3 → E' := fun k => ⟨pu k, (hpu k).2⟩
  obtain ⟨α, hα_f, hα_inv, hα_fix, hα_two⟩ :=
    exists_side_inv (fun a => (e a).1) r e₀ (congrArg Prod.fst he₀) hdegX
  obtain ⟨β, hβ_f, hβ_inv, hβ_fix, hβ_two⟩ :=
    exists_side_inv (fun a => (e a).2) u e₀ (congrArg Prod.snd he₀) hdegY
  let D := E' × Bool
  let τ₁ : Equiv.Perm D :=
    { toFun := fun d => (d.1, !d.2)
      invFun := fun d => (d.1, !d.2)
      left_inv := fun ⟨a, s⟩ => by simp
      right_inv := fun ⟨a, s⟩ => by simp }
  let τ₂ : Equiv.Perm D :=
    { toFun := fun d => if d.2 then (β d.1, true) else (α d.1, false)
      invFun := fun d => if d.2 then (β d.1, true) else (α d.1, false)
      left_inv := fun ⟨a, s⟩ => by cases s <;> simp [hα_inv, hβ_inv]
      right_inv := fun ⟨a, s⟩ => by cases s <;> simp [hα_inv, hβ_inv] }
  have hτ₁ : ∀ d : D, τ₁ (τ₁ d) = d := fun ⟨a, s⟩ => by simp [τ₁]
  have hτ₁_ne : ∀ d : D, τ₁ d ≠ d := fun ⟨a, s⟩ h => by
    have hs := congrArg Prod.snd h
    cases s <;> simp [τ₁] at hs
  have hτ₂ : ∀ d : D, τ₂ (τ₂ d) = d := fun ⟨a, s⟩ => by cases s <;> simp [τ₂, hα_inv, hβ_inv]
  let h := τ₁ * τ₂
  let dartOfPort : Bool × Fin 3 → D
    | (false, j) => (pr' j, false)
    | (true, k) => (pu' k, true)
  have hdart_inj : Function.Injective dartOfPort := by
    rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ heq
    cases s₁ <;> cases s₂ <;> dsimp only [dartOfPort] at heq
    · exact congrArg (Prod.mk false) (hpr_inj (congrArg Subtype.val (Prod.mk.inj heq).1))
    · exact absurd (Prod.mk.inj heq).2 (by decide)
    · exact absurd (Prod.mk.inj heq).2 (by decide)
    · exact congrArg (Prod.mk true) (hpu_inj (congrArg Subtype.val (Prod.mk.inj heq).1))
  have hdart_port (p : Bool × Fin 3) : τ₂ (dartOfPort p) = dartOfPort p := by
    rcases p with ⟨s, t⟩
    cases s
    · exact Prod.ext ((hα_fix (pr' t)).mpr (hpr t).1) rfl
    · exact Prod.ext ((hβ_fix (pu' t)).mpr (hpu t).1) rfl
  have hfibX := fiber_eq_insert_image (fun a => (e a).1) r e₀ pr
    (congrArg Prod.fst he₀) (by simpa using hdegX r) hpr hpr_inj
  have hfibY := fiber_eq_insert_image (fun a => (e a).2) u e₀ pu
    (congrArg Prod.snd he₀) (by simpa using hdegY u) hpu hpu_inj
  have hport_surj (d : D) (hd : τ₂ d = d) : ∃ p : Bool × Fin 3, dartOfPort p = d := by
    rcases d with ⟨a, s⟩
    cases s
    · have hαa : α a = a := by simpa [τ₂] using congrArg Prod.fst hd
      have hfa : (e a.1).1 = r := (hα_fix a).mp hαa
      have hmem : a.1 ∈ insert e₀ (univ.image pr) := hfibX ▸ mem_filter.mpr ⟨mem_univ _, hfa⟩
      rcases mem_insert.mp hmem with h0 | himg
      · exact (a.2 h0).elim
      · obtain ⟨j, _, hj⟩ := mem_image.mp himg
        exact ⟨(false, j), Prod.ext (Subtype.ext hj) rfl⟩
    · have hβa : β a = a := by simpa [τ₂] using congrArg Prod.fst hd
      have hfa : (e a.1).2 = u := (hβ_fix a).mp hβa
      have hmem : a.1 ∈ insert e₀ (univ.image pu) := hfibY ▸ mem_filter.mpr ⟨mem_univ _, hfa⟩
      rcases mem_insert.mp hmem with h0 | himg
      · exact (a.2 h0).elim
      · obtain ⟨k, _, hk⟩ := mem_image.mp himg
        exact ⟨(true, k), Prod.ext (Subtype.ext hk) rfl⟩
  obtain ⟨pair, hpair_dart⟩ :
      ∃ pair : Bool × Fin 3 → Bool × Fin 3,
        ∀ p, dartOfPort (pair p) = portMate τ₁ τ₂ (dartOfPort p) :=
    ⟨fun p => Classical.choose (hport_surj (portMate τ₁ τ₂ (dartOfPort p))
        (portMate_isPort τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ (hdart_port p))),
     fun p => Classical.choose_spec (hport_surj (portMate τ₁ τ₂ (dartOfPort p))
        (portMate_isPort τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ (hdart_port p)))⟩
  have hpair_ne (p : Bool × Fin 3) : pair p ≠ p := fun heq =>
    portMate_ne τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ (hdart_port p)
      ((hpair_dart p).symm.trans (congrArg dartOfPort heq))
  have hpair_invol (p : Bool × Fin 3) : pair (pair p) = p := by
    apply hdart_inj
    rw [hpair_dart, hpair_dart]
    exact portMate_invol τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ (hdart_port p)
  let edgeComp (p : Bool × Fin 3) : Finset E' := (hOrbit h (dartOfPort p)).image Prod.fst
  have hedgeComp_mem_iff (p : Bool × Fin 3) (a : E') (s : Bool) :
      a ∈ edgeComp p ↔ (a, s) ∈ hOrbit h (dartOfPort p) := by
    constructor
    · intro ha
      obtain ⟨⟨a', s'⟩, hmem, heq⟩ := mem_image.mp ha
      dsimp at heq
      subst heq
      by_cases hs : s' = s
      · simpa [hs] using hmem
      · have hne : (!s') = s := by
          cases s' <;> cases s <;> first | rfl | exact (hs rfl).elim
        have h1 : τ₁ (a', s') ∈ hOrbit h (dartOfPort p) :=
          hOrbit_closed_tau1 τ₁ τ₂ hτ₁ hτ₂ (hdart_port p) hmem
        have htau : τ₁ (a', s') = (a', s) := Prod.ext rfl hne
        exact htau ▸ h1
    · intro hmem
      exact mem_image.mpr ⟨(a, s), hmem, rfl⟩
  have hedgeComp_closed_α (p : Bool × Fin 3) (a : E') (ha : a ∈ edgeComp p) :
      α a ∈ edgeComp p := by
    have hmem : (a, false) ∈ hOrbit h (dartOfPort p) := (hedgeComp_mem_iff p a false).mp ha
    have h2 : τ₂ (a, false) ∈ hOrbit h (dartOfPort p) :=
      hOrbit_closed_tau2 τ₁ τ₂ hτ₁ hτ₂ (hdart_port p) hmem
    have htau : τ₂ (a, false) = (α a, false) := rfl
    exact (hedgeComp_mem_iff p (α a) false).mpr (htau ▸ h2)
  have hedgeComp_closed_β (p : Bool × Fin 3) (a : E') (ha : a ∈ edgeComp p) :
      β a ∈ edgeComp p := by
    have hmem : (a, true) ∈ hOrbit h (dartOfPort p) := (hedgeComp_mem_iff p a true).mp ha
    have h2 : τ₂ (a, true) ∈ hOrbit h (dartOfPort p) :=
      hOrbit_closed_tau2 τ₁ τ₂ hτ₁ hτ₂ (hdart_port p) hmem
    have htau : τ₂ (a, true) = (β a, true) := rfl
    exact (hedgeComp_mem_iff p (β a) true).mpr (htau ▸ h2)
  have hedgeComp_ports (p q : Bool × Fin 3) :
      dartOfPort q ∈ hOrbit h (dartOfPort p) ↔ q = p ∨ q = pair p := by
    constructor
    · intro hmem
      rcases port_mem_hOrbit_cases τ₁ τ₂ hτ₁ hτ₁_ne hτ₂ (hdart_port p) (hdart_port q) hmem with
        h1 | h2
      · exact Or.inl (hdart_inj h1)
      · exact Or.inr (hdart_inj (h2.trans (hpair_dart p).symm))
    · rintro (rfl | rfl)
      · exact self_mem_hOrbit h (dartOfPort q)
      · rw [hpair_dart]
        exact portMate_mem_hOrbit τ₁ τ₂ (dartOfPort p)
  have hedgeComp_pr_mem (p : Bool × Fin 3) (j : Fin 3) :
      pr' j ∈ edgeComp p ↔ (false, j) = p ∨ (false, j) = pair p := by
    rw [hedgeComp_mem_iff p (pr' j) false]
    exact hedgeComp_ports p (false, j)
  have hedgeComp_pu_mem (p : Bool × Fin 3) (k : Fin 3) :
      pu' k ∈ edgeComp p ↔ (true, k) = p ∨ (true, k) = pair p := by
    rw [hedgeComp_mem_iff p (pu' k) true]
    exact hedgeComp_ports p (true, k)
  have hsgn_eq (p : Bool × Fin 3) :
      (∑ j : Fin 3, if pr' j ∈ edgeComp p then sgn (c₀ (pr j)) else 0) =
      (∑ k : Fin 3, if pu' k ∈ edgeComp p then sgn (c₀ (pu k)) else 0) := by
    have hX := sum_sgn_eq_ports (fun a => (e a).1) r e₀ pr (congrArg Prod.fst he₀) hdegX
      hpr hpr_inj α hα_f hα_fix hα_two c₀ hc₀X (edgeComp p) (hedgeComp_closed_α p)
    have hY := sum_sgn_eq_ports (fun a => (e a).2) u e₀ pu (congrArg Prod.snd he₀) hdegY
      hpu hpu_inj β hβ_f hβ_fix hβ_two c₀ hc₀Y (edgeComp p) (hedgeComp_closed_β p)
    exact hX.symm.trans hY
  have hcol_ru {j k : Fin 3} (hp : pair (false, j) = (true, k)) :
      c₀ (pr j) = c₀ (pu k) := by
    have hsum := hsgn_eq (false, j)
    have hL : (∑ t : Fin 3, if pr' t ∈ edgeComp (false, j) then sgn (c₀ (pr t)) else 0) =
        sgn (c₀ (pr j)) := by
      rw [Finset.sum_eq_single j]
      · simp only [hedgeComp_pr_mem, true_or, ↓reduceIte]
      · intro t _ hne
        simp only [hedgeComp_pr_mem, hp, Prod.mk.injEq, true_and, hne, Bool.false_eq_true,
          false_and, or_self, ↓reduceIte]
      · intro hj; exact (hj (mem_univ j)).elim
    have hR : (∑ t : Fin 3, if pu' t ∈ edgeComp (false, j) then sgn (c₀ (pu t)) else 0) =
        sgn (c₀ (pu k)) := by
      rw [Finset.sum_eq_single k]
      · simp only [hedgeComp_pu_mem, hp, or_true, ↓reduceIte]
      · intro t _ hne
        simp only [hedgeComp_pu_mem, hp, Prod.mk.injEq, Bool.true_eq_false, false_and, true_and,
          hne, or_self, ↓reduceIte]
      · intro hk; exact (hk (mem_univ k)).elim
    rw [hL, hR] at hsum
    cases h1 : c₀ (pr j) <;> cases h2 : c₀ (pu k) <;> simp [sgn, h1, h2] at hsum ⊢
  have hcol_rr {j₁ j₂ : Fin 3} (hp : pair (false, j₁) = (false, j₂)) :
      c₀ (pr j₁) ≠ c₀ (pr j₂) := by
    have hne : j₁ ≠ j₂ := fun h => hpair_ne (false, j₁) (by rw [hp, h])
    have hsum := hsgn_eq (false, j₁)
    have hL : (∑ t : Fin 3, if pr' t ∈ edgeComp (false, j₁) then sgn (c₀ (pr t)) else 0) =
        sgn (c₀ (pr j₁)) + sgn (c₀ (pr j₂)) := by
      have hite : ∀ t : Fin 3,
          (if pr' t ∈ edgeComp (false, j₁) then sgn (c₀ (pr t)) else 0) =
          (if t = j₁ ∨ t = j₂ then sgn (c₀ (pr t)) else 0) := by
        intro t
        simp only [hedgeComp_pr_mem, hp, Prod.mk.injEq, true_and]
      simp_rw [hite, ← sum_filter]
      have hfilt : (univ.filter fun t : Fin 3 => t = j₁ ∨ t = j₂) = {j₁, j₂} := by
        ext t; simp
      rw [hfilt, sum_pair hne]
    have hR : (∑ t : Fin 3, if pu' t ∈ edgeComp (false, j₁) then sgn (c₀ (pu t)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      simp only [hedgeComp_pu_mem, hp, Prod.mk.injEq, Bool.true_eq_false, false_and, or_self,
        ↓reduceIte]
    rw [hL, hR] at hsum
    cases h1 : c₀ (pr j₁) <;> cases h2 : c₀ (pr j₂) <;> simp [sgn, h1, h2] at hsum ⊢
  have hcol_uu {k₁ k₂ : Fin 3} (hp : pair (true, k₁) = (true, k₂)) :
      c₀ (pu k₁) ≠ c₀ (pu k₂) := by
    have hne : k₁ ≠ k₂ := fun h => hpair_ne (true, k₁) (by rw [hp, h])
    have hsum := hsgn_eq (true, k₁)
    have hL : (∑ t : Fin 3, if pr' t ∈ edgeComp (true, k₁) then sgn (c₀ (pr t)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      simp only [hedgeComp_pr_mem, hp, Prod.mk.injEq, Bool.false_eq_true, false_and, or_self,
        ↓reduceIte]
    have hR : (∑ t : Fin 3, if pu' t ∈ edgeComp (true, k₁) then sgn (c₀ (pu t)) else 0) =
        sgn (c₀ (pu k₁)) + sgn (c₀ (pu k₂)) := by
      have hite : ∀ t : Fin 3,
          (if pu' t ∈ edgeComp (true, k₁) then sgn (c₀ (pu t)) else 0) =
          (if t = k₁ ∨ t = k₂ then sgn (c₀ (pu t)) else 0) := by
        intro t
        simp only [hedgeComp_pu_mem, hp, Prod.mk.injEq, true_and]
      simp_rw [hite, ← sum_filter]
      have hfilt : (univ.filter fun t : Fin 3 => t = k₁ ∨ t = k₂) = {k₁, k₂} := by
        ext t; simp
      rw [hfilt, sum_pair hne]
    rw [hL, hR] at hsum
    cases h1 : c₀ (pu k₁) <;> cases h2 : c₀ (pu k₂) <;> simp [sgn, h1, h2] at hsum ⊢
  have flip3_inv (p₁ p₂ p₃ : Bool × Fin 3) (b₁ b₂ b₃ : Bool) :
      let flip : E' → Bool := fun a =>
        if a ∈ edgeComp p₁ then b₁
        else if a ∈ edgeComp p₂ then b₂
        else if a ∈ edgeComp p₃ then b₃
        else false
      (∀ a, flip (α a) = flip a) ∧ (∀ a, flip (β a) = flip a) := by
    have hiff_α (p : Bool × Fin 3) (a : E') : α a ∈ edgeComp p ↔ a ∈ edgeComp p :=
      ⟨fun h => hα_inv a ▸ hedgeComp_closed_α p (α a) h, hedgeComp_closed_α p a⟩
    have hiff_β (p : Bool × Fin 3) (a : E') : β a ∈ edgeComp p ↔ a ∈ edgeComp p :=
      ⟨fun h => hβ_inv a ▸ hedgeComp_closed_β p (β a) h, hedgeComp_closed_β p a⟩
    exact ⟨fun a => by simp only [hiff_α], fun a => by simp only [hiff_β]⟩
  by_cases hcase : ∀ j : Fin 3, (pair (false, j)).1 = true
  · -- Each pair connects `r` and `u`.
    let f : Fin 3 → Fin 3 := fun j => (pair (false, j)).2
    have hpair_f (j : Fin 3) : pair (false, j) = (true, f j) :=
      Prod.ext (hcase j) rfl
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      have h1 : pair (false, j₁) = pair (false, j₂) := by rw [hpair_f, hpair_f, heq]
      have h2 := congrArg pair h1
      rw [hpair_invol, hpair_invol] at h2
      exact (Prod.mk.inj h2).2
    have hf_surj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩ |>.2
    have hbuild_I (j : Fin 3) : ∃ c, PartnerColoring e r u e₀ pr pu j (f j) c := by
      let b : Fin 3 → Bool := fun t => xor (c₀ (pr t)) (decide (t = j))
      let flip : E' → Bool := fun a =>
        if a ∈ edgeComp (false, 0) then b 0
        else if a ∈ edgeComp (false, 1) then b 1
        else if a ∈ edgeComp (false, 2) then b 2
        else false
      have hinv := flip3_inv (false, 0) (false, 1) (false, 2) (b 0) (b 1) (b 2)
      have hflip_pr (t : Fin 3) : flip (pr' t) = b t := by
        have hmem (s : Fin 3) : pr' t ∈ edgeComp (false, s) ↔ t = s := by
          simp only [hedgeComp_pr_mem, hpair_f, Prod.mk.injEq, true_and, Bool.false_eq_true,
            false_and, or_false]
        dsimp only [flip]
        rcases fin3_cases t with rfl | rfl | rfl
        · rw [if_pos ((hmem 0).mpr rfl)]
        · rw [if_neg (mt (hmem 0).mp (by decide)), if_pos ((hmem 1).mpr rfl)]
        · rw [if_neg (mt (hmem 0).mp (by decide)), if_neg (mt (hmem 1).mp (by decide)),
            if_pos ((hmem 2).mpr rfl)]
      have hflip_pu (t : Fin 3) : flip (pu' (f t)) = b t := by
        have hmem (s : Fin 3) : pu' (f t) ∈ edgeComp (false, s) ↔ t = s := by
          simp only [hedgeComp_pu_mem, hpair_f, Prod.mk.injEq, Bool.true_eq_false, false_and,
            true_and, false_or, hf_inj.eq_iff]
        dsimp only [flip]
        rcases fin3_cases t with rfl | rfl | rfl
        · rw [if_pos ((hmem 0).mpr rfl)]
        · rw [if_neg (mt (hmem 0).mp (by decide)), if_pos ((hmem 1).mpr rfl)]
        · rw [if_neg (mt (hmem 0).mp (by decide)), if_neg (mt (hmem 1).mp (by decide)),
            if_pos ((hmem 2).mpr rfl)]
      refine build_partner_coloring e r u e₀ pr pu he₀ hdegX hdegY hpr hpr_inj hpu hpu_inj
        c₀ hc₀X hc₀Y α β hα_f hα_fix hα_two hβ_f hβ_fix hβ_two flip hinv.1 hinv.2 j (f j) ?_ ?_
      · intro t
        change xor (c₀ (pr t)) (flip (pr' t)) = decide (t = j)
        rw [hflip_pr t]
        exact xor_xor_right (c₀ (pr t)) (decide (t = j))
      · intro k'
        obtain ⟨t, rfl⟩ := hf_surj k'
        change xor (c₀ (pu (f t))) (flip (pu' (f t))) = decide (f t = f j)
        rw [hflip_pu t, ← hcol_ru (hpair_f t)]
        have hdec : decide (f t = f j) = decide (t = j) := by simp only [hf_inj.eq_iff]
        rw [hdec]
        exact xor_xor_right (c₀ (pr t)) (decide (t = j))
    by_cases h0 : f 0 = i
    · refine ⟨1, 2, by decide, ⟨f 1, fun h => absurd (hf_inj (h.trans h0.symm)) (by decide),
        hbuild_I 1⟩, ⟨f 2, fun h => absurd (hf_inj (h.trans h0.symm)) (by decide), hbuild_I 2⟩⟩
    · by_cases h1 : f 1 = i
      · refine ⟨0, 2, by decide, ⟨f 0, h0, hbuild_I 0⟩,
          ⟨f 2, fun h => absurd (hf_inj (h.trans h1.symm)) (by decide), hbuild_I 2⟩⟩
      · refine ⟨0, 1, by decide, ⟨f 0, h0, hbuild_I 0⟩, ⟨f 1, h1, hbuild_I 1⟩⟩
  · -- One pair connects `r` and `u`. The other two pairs stay at their vertices.
    obtain ⟨j₁, hj₁⟩ := Classical.not_forall.mp hcase
    have hj₁_false : (pair (false, j₁)).1 = false := Bool.eq_false_iff.mpr hj₁
    let j₂ : Fin 3 := (pair (false, j₁)).2
    have hpair_rr : pair (false, j₁) = (false, j₂) := Prod.ext hj₁_false rfl
    have hj₁₂ : j₁ ≠ j₂ := fun h => hpair_ne (false, j₁) (by rw [hpair_rr, h])
    obtain ⟨j₃, hj₃₁, hj₃₂, hj_all⟩ := fin3_third j₁ j₂ hj₁₂
    have hj₃_true : (pair (false, j₃)).1 = true := by
      cases hs : (pair (false, j₃)).1 with
      | true => rfl
      | false =>
        let j' := (pair (false, j₃)).2
        have hp3 : pair (false, j₃) = (false, j') := Prod.ext hs rfl
        have hne1 : j' ≠ j₁ := by
          intro h
          have := congrArg pair (hp3.trans (congrArg (Prod.mk false) h))
          rw [hpair_invol, hpair_rr] at this
          exact hj₃₂ (Prod.mk.inj this).2
        have hne2 : j' ≠ j₂ := by
          intro h
          have := congrArg pair (hp3.trans (congrArg (Prod.mk false) h))
          rw [hpair_invol, ← hpair_rr, hpair_invol] at this
          exact hj₃₁ (Prod.mk.inj this).2
        have hne3 : j' ≠ j₃ := fun h => hpair_ne (false, j₃) (hp3.trans (congrArg (Prod.mk false) h))
        rcases hj_all j' with h | h | h
        · exact (hne1 h).elim
        · exact (hne2 h).elim
        · exact (hne3 h).elim
    let k₃ : Fin 3 := (pair (false, j₃)).2
    have hpair_ru : pair (false, j₃) = (true, k₃) := Prod.ext hj₃_true rfl
    obtain ⟨k₁, k₂, hk₁₂, hk₁₃, hk₂₃, hk_all⟩ := fin3_compl_pair k₃
    have hpair_uu : pair (true, k₁) = (true, k₂) := by
      rcases hp : pair (true, k₁) with ⟨s, t⟩
      cases s with
      | false =>
        rcases hj_all t with rfl | rfl | rfl
        · have := congrArg pair hp
          rw [hpair_invol, hpair_rr] at this
          exact Bool.noConfusion (congrArg Prod.fst this)
        · have := congrArg pair hp
          rw [hpair_invol, ← hpair_rr, hpair_invol] at this
          exact Bool.noConfusion (congrArg Prod.fst this)
        · have := congrArg pair hp
          rw [hpair_invol, hpair_ru] at this
          exact (hk₁₃ (Prod.mk.inj this).2).elim
      | true =>
        have hne1 : t ≠ k₁ := fun h => hpair_ne (true, k₁) (by rw [hp, h])
        have hne3 : t ≠ k₃ := by
          intro h
          have := congrArg pair (hp.trans (congrArg (Prod.mk true) h))
          rw [hpair_invol, ← hpair_ru, hpair_invol] at this
          exact Bool.noConfusion (congrArg Prod.fst this)
        rcases hk_all t with rfl | rfl | rfl
        · exact (hne1 rfl).elim
        · rfl
        · exact (hne3 rfl).elim
    let kStar : Fin 3 := if k₁ = i then k₂ else k₁
    have hkStar_ne : kStar ≠ i := by
      by_cases h : k₁ = i
      · simp [kStar, h, h ▸ hk₁₂.symm]
      · simp [kStar, h]
    have hkStar_mem : kStar = k₁ ∨ kStar = k₂ := by
      by_cases h : k₁ = i <;> simp [kStar, h]
    have hdiff_r : c₀ (pr j₁) ≠ c₀ (pr j₂) := hcol_rr hpair_rr
    have hdiff_u : c₀ (pu k₁) ≠ c₀ (pu k₂) := hcol_uu hpair_uu
    have heq_ru : c₀ (pr j₃) = c₀ (pu k₃) := hcol_ru hpair_ru
    have hbuild_II (j : Fin 3) (hj : j = j₁ ∨ j = j₂) :
        ∃ c, PartnerColoring e r u e₀ pr pu j kStar c := by
      let b_rr : Bool := !(c₀ (pr j))
      let b_uu : Bool := !(c₀ (pu kStar))
      let b_ru : Bool := c₀ (pr j₃)
      let flip : E' → Bool := fun a =>
        if a ∈ edgeComp (false, j₁) then b_rr
        else if a ∈ edgeComp (true, k₁) then b_uu
        else if a ∈ edgeComp (false, j₃) then b_ru
        else false
      have hinv := flip3_inv (false, j₁) (true, k₁) (false, j₃) b_rr b_uu b_ru
      have hpr_in_rr (t : Fin 3) : pr' t ∈ edgeComp (false, j₁) ↔ t = j₁ ∨ t = j₂ := by
        simp only [hedgeComp_pr_mem, hpair_rr, Prod.mk.injEq, true_and]
      have hpr_not_uu (t : Fin 3) : pr' t ∉ edgeComp (true, k₁) := by
        simp only [hedgeComp_pr_mem, hpair_uu, Prod.mk.injEq, Bool.false_eq_true, false_and,
          or_self, not_false_eq_true]
      have hpr_in_ru (t : Fin 3) : pr' t ∈ edgeComp (false, j₃) ↔ t = j₃ := by
        simp only [hedgeComp_pr_mem, hpair_ru, Prod.mk.injEq, true_and, Bool.false_eq_true,
          false_and, or_false]
      have hpu_not_rr (t : Fin 3) : pu' t ∉ edgeComp (false, j₁) := by
        simp only [hedgeComp_pu_mem, hpair_rr, Prod.mk.injEq, Bool.true_eq_false, false_and,
          or_self, not_false_eq_true]
      have hpu_in_uu (t : Fin 3) : pu' t ∈ edgeComp (true, k₁) ↔ t = k₁ ∨ t = k₂ := by
        simp only [hedgeComp_pu_mem, hpair_uu, Prod.mk.injEq, true_and]
      have hpu_in_ru (t : Fin 3) : pu' t ∈ edgeComp (false, j₃) ↔ t = k₃ := by
        simp only [hedgeComp_pu_mem, hpair_ru, Prod.mk.injEq, Bool.true_eq_false, false_and,
          true_and, false_or]
      refine build_partner_coloring e r u e₀ pr pu he₀ hdegX hdegY hpr hpr_inj hpu hpu_inj
        c₀ hc₀X hc₀Y α β hα_f hα_fix hα_two hβ_f hβ_fix hβ_two flip hinv.1 hinv.2 j kStar ?_ ?_
      · intro t
        change xor (c₀ (pr t)) (flip (pr' t)) = decide (t = j)
        rcases hj_all t with ht | ht | ht
        · rw [ht]
          have hf : flip (pr' j₁) = b_rr := by
            dsimp only [flip]; rw [if_pos ((hpr_in_rr j₁).mpr (Or.inl rfl))]
          rw [hf]
          rcases hj with hjEq | hjEq
          · simp only [b_rr, hjEq, decide_true]; exact xor_not_self _
          · simp only [b_rr, hjEq, decide_eq_false hj₁₂]; exact xor_not_of_ne hdiff_r
        · rw [ht]
          have hf : flip (pr' j₂) = b_rr := by
            dsimp only [flip]; rw [if_pos ((hpr_in_rr j₂).mpr (Or.inr rfl))]
          rw [hf]
          rcases hj with hjEq | hjEq
          · simp only [b_rr, hjEq, decide_eq_false hj₁₂.symm]; exact xor_not_of_ne hdiff_r.symm
          · simp only [b_rr, hjEq, decide_true]; exact xor_not_self _
        · rw [ht]
          have hnot : pr' j₃ ∉ edgeComp (false, j₁) := by
            rw [hpr_in_rr]; exact not_or.mpr ⟨hj₃₁, hj₃₂⟩
          have hf : flip (pr' j₃) = b_ru := by
            dsimp only [flip]
            rw [if_neg hnot, if_neg (hpr_not_uu j₃), if_pos ((hpr_in_ru j₃).mpr rfl)]
          have hne : j₃ ≠ j := by rcases hj with hjEq | hjEq <;> rw [hjEq] <;> assumption
          rw [hf, decide_eq_false hne]
          exact xor_self_false _
      · intro t
        change xor (c₀ (pu t)) (flip (pu' t)) = decide (t = kStar)
        rcases hk_all t with ht | ht | ht
        · rw [ht]
          have hf : flip (pu' k₁) = b_uu := by
            dsimp only [flip]
            rw [if_neg (hpu_not_rr k₁), if_pos ((hpu_in_uu k₁).mpr (Or.inl rfl))]
          rw [hf]
          rcases hkStar_mem with hk | hk
          · simp only [b_uu, hk, decide_true]; exact xor_not_self _
          · simp only [b_uu, hk, decide_eq_false hk₁₂]; exact xor_not_of_ne hdiff_u
        · rw [ht]
          have hf : flip (pu' k₂) = b_uu := by
            dsimp only [flip]
            rw [if_neg (hpu_not_rr k₂), if_pos ((hpu_in_uu k₂).mpr (Or.inr rfl))]
          rw [hf]
          rcases hkStar_mem with hk | hk
          · simp only [b_uu, hk, decide_eq_false hk₁₂.symm]; exact xor_not_of_ne hdiff_u.symm
          · simp only [b_uu, hk, decide_true]; exact xor_not_self _
        · rw [ht]
          have hnot : pu' k₃ ∉ edgeComp (true, k₁) := by
            rw [hpu_in_uu]; exact not_or.mpr ⟨hk₁₃.symm, hk₂₃.symm⟩
          have hf : flip (pu' k₃) = b_ru := by
            dsimp only [flip]
            rw [if_neg (hpu_not_rr k₃), if_neg hnot, if_pos ((hpu_in_ru k₃).mpr rfl)]
          have hne : k₃ ≠ kStar := by
            rcases hkStar_mem with hk | hk <;> rw [hk]
            · exact hk₁₃.symm
            · exact hk₂₃.symm
          rw [hf, decide_eq_false hne]
          simp only [b_ru, heq_ru]; exact xor_self_false _
    exact ⟨j₁, j₂, hj₁₂, ⟨kStar, hkStar_ne, hbuild_II j₁ (Or.inl rfl)⟩,
      ⟨kStar, hkStar_ne, hbuild_II j₂ (Or.inr rfl)⟩⟩

#print axioms PartnerColoring.ne_r
#print axioms PartnerColoring.ne_u
#print axioms exists_two_partner_pairs

end

end CutParityLaw
