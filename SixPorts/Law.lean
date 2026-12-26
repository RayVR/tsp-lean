import SixPorts.Mix
import SixPorts.Count
import SixPorts.Prices
import DartMatching

/-!
# A mixture of rows for a stub set

For a stub set `T` with zero or three elements, a finite mixture of rows has price zero
for each marked comparison and for each stub in `T`. Each row is zero on the stubs that
are not in `T`.

* `CutParityLaw.two_thirds_darts` gives a mixture of dart sets of the split graph. Each
  dart is selected with mass `2/3`.
* `exists_readout` changes each dart set into a row.
* A bit with mass `2/3` for the value one has mean payoff zero.
-/

namespace RailBridge.Trail.Ports

/-- A bit that is one with mass `2/3` has mean payoff zero. -/
theorem mass_zero {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (b : Ω → Bool)
    (htot : ∑ w, μ w = 1) (hm : (∑ w, if b w then μ w else 0) = 2 / 3) :
    ∑ w, μ w * zeroPay (((b w).toNat : ℕ) : ZMod 2) = 0 := by
  have hpt : ∀ w, μ w * zeroPay (((b w).toNat : ℕ) : ZMod 2)
      = 2 * μ w - 3 * (if b w then μ w else 0) := by
    intro w
    cases b w
    · rw [if_neg Bool.false_ne_true, Bool.toNat_false, Nat.cast_zero, zeroPay_zero]
      ring
    · rw [if_pos (rfl : true = true), Bool.toNat_true, Nat.cast_one, zeroPay_one]
      ring
  calc ∑ w, μ w * zeroPay (((b w).toNat : ℕ) : ZMod 2)
      = ∑ w, (2 * μ w - 3 * (if b w then μ w else 0)) :=
        Finset.sum_congr rfl fun w _ => hpt w
    _ = 2 * ∑ w, μ w - 3 * ∑ w, (if b w then μ w else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 0 := by
        rw [htot, hm]
        norm_num

/-- A mixture of rows with price zero for each marked comparison and for each stub in `T`,
and with the value zero on each stub that is not in `T`.
Each internal pin also has mean price zero. -/
theorem select_stubs {V : Type} [Fintype V] [DecidableEq V] (G : Ports V) (h : G.Regular)
    (T : Finset (Fin 6)) (hT : T.card = 0 ∨ T.card = 3) :
    ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (R : I → G.rows),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
      (∀ v, ∑ i, μ i * zeroPay (G.d v (R i)) = 0) ∧
      (∀ j, j ∈ T → ∑ i, μ i * zeroPay (G.x (R i) j) = 0) ∧
      (∀ p, G.rev p ≠ p → ∑ i, μ i * zeroPay ((R i).val p) = 0) ∧
      ∀ i j, j ∉ T → G.x (R i) j = 0 := by
  obtain ⟨Ω, hΩ, μ, X, hμ, htot, hrev, heven, hmass⟩ :=
    CutParityLaw.two_thirds_darts (G.site T) (G.revD T) (G.revD_involutive T)
      (site_ne_site_revD h T) (split_degree h T hT) (no_bridge h T hT)
  choose R hRpin hRd using fun w => exists_readout G T (X w) (hrev w) (heven w)
  refine ⟨Ω, hΩ, μ, R, hμ, htot, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [hRd]
    exact mass_zero μ (fun w => X w (Sum.inr (Sum.inl (v, false)))) htot (hmass _)
  · intro j hj
    have e : ∀ w, G.x (R w) j
        = (((X w (Sum.inr (Sum.inr (⟨j, hj⟩, false)))).toNat : ℕ) : ZMod 2) := fun w => by
      rw [G.x_apply, hRpin, pinBit_stub_mem G T (X w) j hj]
    simp only [e]
    exact mass_zero μ (fun w => X w (Sum.inr (Sum.inr (⟨j, hj⟩, false)))) htot (hmass _)
  · intro p hp
    simp only [hRpin, pinBit_link G T _ p hp]
    exact mass_zero μ (fun w => X w (Sum.inl ⟨p,hp⟩)) htot (hmass _)
  · intro w j hj
    rw [G.x_apply, hRpin, pinBit_stub_not_mem G T (X w) j hj, Bool.toNat_false,
      Nat.cast_zero]

end RailBridge.Trail.Ports

#print axioms RailBridge.Trail.Ports.select_stubs

namespace RailBridge.Trail.Ports

/-- A mixture of rows with marked price zero and an even-invariant boundary law.

The theorem `select_stubs` gives, for a set `T` of zero or three boundary positions, a mixture
with marked price zero, with price zero at the positions of `T`, and with boundary letters
zero at the other positions. The pivot positions `t` come from `exists_pivot_span`. The
mixtures for `∅` and for the image of `t` are combined with `exists_combined_mixture`. The
small word of a row of the second mixture is its boundary word at the positions of `t`. -/
theorem exists_marked {V : Type} [Fintype V] [DecidableEq V] (G : Ports V) (h : G.Regular) :
    ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (R : I → G.rows),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
      (∀ z : Word 6, (∑ k, z k) = 0 → ∀ f : Word 6 → ℝ,
        (∑ i, μ i * f (G.x (R i) + z)) = ∑ i, μ i * f (G.x (R i))) ∧
      ∀ v, (∑ i, μ i * zeroPay (G.d v (R i))) = 0 := by
  classical
  haveI : Fintype ↥G.rows := Fintype.ofFinite _
  -- Three pivot positions: each even word is `place t w + G.x k` with `k` in the kernel.
  obtain ⟨t, hspan⟩ := exists_pivot_span G.x G.d G.y G.exists_row G.x_even
  -- The first mixture has boundary word zero.
  obtain ⟨I, _, μ, R, hμ, htotal, hprice, -, -, hzero⟩ := G.select_stubs h ∅ (Or.inl Finset.card_empty)
  have hzero' : ∀ i, G.x (R i) = 0 := fun i => funext fun j => hzero i j (by simp)
  -- The second mixture has its boundary letters at the positions of `t`.
  obtain ⟨J, _, ν, S, hν, htotal', hprice', hpay, -, hsupp⟩ :=
    G.select_stubs h (Finset.univ.map t) (Or.inr (by simp))
  have hs : ∀ j, (∑ k, G.x (S j) (t k)) = 0 := fun j =>
    even_restrict t (G.x (S j)) (hsupp j) (G.x_even (S j))
  have hpay' : ∀ k, (∑ j, ν j * zeroPay (G.x (S j) (t k))) = 0 := fun k =>
    hpay (t k) (Finset.mem_map_of_mem t (Finset.mem_univ k))
  have hplace : ∀ j, G.x (S j) = place t (fun k => G.x (S j) (t k)) := fun j =>
    place_restrict t (G.x (S j)) (hsupp j)
  exact exists_combined_mixture G.x G.d t μ R hμ htotal hprice hzero' ν S hν htotal' hprice'
    (fun j k => G.x (S j) (t k)) hs hpay' hplace hspan

#print axioms exists_marked

end RailBridge.Trail.Ports

namespace RailBridge.Trail.Ports

private theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b
  decide

private theorem pay_eq (b : ZMod 2) (t : ℝ) :
    t * zeroPay b = 2 * t - 3 * (if b = 1 then t else 0) := by
  rcases bit_cases b with rfl | rfl
  · show t * (if (0 : ZMod 2) = 0 then (2 : ℝ) else -1) =
      2 * t - 3 * (if (0 : ZMod 2) = 1 then t else 0)
    rw [if_pos rfl, if_neg (show ¬((0 : ZMod 2) = 1) by decide)]
    ring
  · show t * (if (1 : ZMod 2) = 0 then (2 : ℝ) else -1) =
      2 * t - 3 * (if (1 : ZMod 2) = 1 then t else 0)
    rw [if_neg (show ¬((1 : ZMod 2) = 0) by decide), if_pos rfl]
    ring

/-- The price of a bit is `2 - 3 * p`, where `p` is the weight of the value 1. -/
theorem pay_sum {J : Type} [Fintype J] (ν : J → ℝ) (hν : ∑ j, ν j = 1)
    (b : J → ZMod 2) :
    ∑ j, ν j * zeroPay (b j) = 2 - 3 * ∑ j, (if b j = 1 then ν j else 0) :=
  calc ∑ j, ν j * zeroPay (b j)
      = ∑ j, (2 * ν j - 3 * (if b j = 1 then ν j else 0)) :=
        Finset.sum_congr rfl fun j _ => pay_eq (b j) (ν j)
    _ = 2 * ∑ j, ν j - 3 * ∑ j, (if b j = 1 then ν j else 0) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = 2 - 3 * ∑ j, (if b j = 1 then ν j else 0) := by
        rw [hν, mul_one]

/-- The six-port law: a mixture of rows with weight `1 / 32` on each even stub word,
weight `2 / 3` on `d = 1` at each vertex, and a maximum weight of `2 / 3` on `y = 1` and
on `y + d = 1`. -/
theorem six_port_law {V : Type} [Fintype V] [DecidableEq V] (G : Ports V) (h : G.Regular) :
    ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (R : I → G.rows),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
      (∀ z : Word 6, (∑ k, z k) = 0 →
        ∑ i, (if G.x (R i) = z then μ i else 0) = 1 / 32) ∧
      ∀ v, (∑ i, (if G.d v (R i) = 1 then μ i else 0)) = 2 / 3 ∧
        (∑ i, (if G.y v (R i) = 1 then μ i else 0)) ≤ 2 / 3 ∧
        (∑ i, (if G.y v (R i) + G.d v (R i) = 1 then μ i else 0)) ≤ 2 / 3 := by
  letI : Fintype G.rows := Fintype.ofFinite _
  have Hlaw : ∀ e : V → G.rows →ₗ[ZMod 2] ZMod 2,
      (∀ i, e i = G.d i ∨ e i = G.y i ∨ e i = G.y i + G.d i) →
      ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (R : I → G.rows),
        (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
        (∀ z : Word 6, (∑ k, z k) = 0 → ∀ f : Word 6 → ℝ,
          (∑ i, μ i * f (G.x (R i) + z)) = ∑ i, μ i * f (G.x (R i))) ∧
        ∀ v, (∑ i, μ i * zeroPay (e v (R i))) = 0 := by
    intro e he
    obtain ⟨G', hG', R, hx, hd⟩ := G.exists_remark h e he
    obtain ⟨I, hI, μ, S, hpos, hsum, hshift, hpay⟩ := G'.exists_marked hG'
    refine ⟨I, hI, μ, fun i => R (S i), hpos, hsum, fun z hz f => ?_, fun v => ?_⟩
    · have e1 := hshift z hz f
      simp only [hx] at e1
      exact e1
    · have e1 := hpay v
      simp only [hd] at e1
      exact e1
  obtain ⟨J, hJ, ν, S, hpos, hsum, hshift, hpay⟩ :=
    exists_vertex_law G.x G.d G.y G.exists_row Hlaw
  refine ⟨J, hJ, ν, S, hpos, hsum, fun z hz => G.mass_eq ν hsum S hshift z hz, fun v => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hpay v
  have e1 := pay_sum ν hsum fun j => G.d v (S j)
  have e2 := pay_sum ν hsum fun j => G.y v (S j)
  have e3 := pay_sum ν hsum fun j => G.y v (S j) + G.d v (S j)
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

end RailBridge.Trail.Ports

#print axioms RailBridge.Trail.Ports.six_port_law
