import SmallWide

namespace ThetaSize

def width (t : ℕ) : ℕ := 5 * t + 20

def colors (t : ℕ) : ℕ := 2 * width t + 4

def block (t m : ℕ) : ℕ := 2 * m * (2 * colors t + 1)

def height (t m : ℕ) : ℕ := (t + 1) * block t m

def cities (t m : ℕ) : ℕ := block t m + 3 * (height t m - 1)

def envelope (t : ℕ) : ℕ := 540 * (t + 1)

private lemma size_bound {t m : ℕ} (ht : 1 ≤ t)
    (hm : m ≤ (6 * (2 * colors t + 2)) ^ (8 * (width t + 3))) :
    cities t m ≤ envelope t ^ envelope t := by
  let q := envelope t
  let e := 8 * (width t + 3)
  have hq : 0 < q := by simp [q, envelope]
  have hbase : 6 * (2 * colors t + 2) ≤ q := by
    simp only [colors, width, q, envelope]
    nlinarith
  have hmq : m ≤ q ^ e :=
    hm.trans (Nat.pow_le_pow_left hbase _)
  have heq : e + 2 ≤ q := by
    simp only [e, width, q, envelope]
    nlinarith
  have hfactor : 8 * (t + 1) * (2 * colors t + 1) ≤ q ^ 2 := by
    simp only [colors, width, q, envelope, pow_two]
    nlinarith
  have hn : cities t m ≤ 8 * (t + 1) * (2 * colors t + 1) * m := by
    have hsub : height t m - 1 ≤ height t m := Nat.sub_le _ _
    calc
      cities t m ≤ block t m + 3 * height t m := by
        simp only [cities]
        omega
      _ = (1 + 3 * (t + 1)) * block t m := by
        simp only [height]
        ring
      _ ≤ 4 * (t + 1) * block t m := by
        nlinarith [Nat.zero_le (block t m)]
      _ = 8 * (t + 1) * (2 * colors t + 1) * m := by
        simp only [block]
        ring
  calc
    cities t m ≤ 8 * (t + 1) * (2 * colors t + 1) * m := hn
    _ ≤ q ^ 2 * q ^ e := Nat.mul_le_mul hfactor hmq
    _ = q ^ (e + 2) := by rw [pow_add]; ring
    _ ≤ q ^ q := Nat.pow_le_pow_right hq heq
    _ = envelope t ^ envelope t := rfl

private lemma error_bound {t a : ℕ} (ht : 1 ≤ t) (ha : 2 ≤ a) :
    let h := (t + 1) * a
    let n := a + 3 * (h - 1)
    (4 / 3 : ℝ) - (4 * h - 2 : ℕ) / n ≤ 1 / (t : ℝ) := by
  dsimp
  have ha0 : 0 < a := by omega
  have hh : 1 ≤ (t + 1) * a := by nlinarith
  have hfour : 2 ≤ 4 * ((t + 1) * a) := by nlinarith
  have hnNat : 0 < a + 3 * ((t + 1) * a - 1) := by omega
  have htReal : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hnReal : 0 < (a + 3 * ((t + 1) * a - 1) : ℝ) := by exact_mod_cast hnNat
  norm_num only [Nat.cast_sub hfour, Nat.cast_sub hh, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat]
  have hid :
      (4 / 3 : ℝ) - (4 * (((t : ℝ) + 1) * a) - 2) /
          ((a : ℝ) + 3 * (((t : ℝ) + 1) * a - 1)) =
        (4 * (a : ℝ) - 6) /
          (3 * ((a : ℝ) + 3 * (((t : ℝ) + 1) * a - 1))) := by
    field_simp
    ring
  rw [hid]
  apply (le_div_iff₀ htReal).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos (by norm_num) hnReal)).2
  nlinarith

theorem exists_bounded (t : ℕ) (ht : 1 ≤ t) :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H)
      (σ : H × Fin (2 * colors t + 1) → H × Fin (2 * colors t + 1)),
      ThetaFrame.Wide (width t) σ ∧
        ThetaFrame.Robust (width t) σ ∧
        64 ≤ cities t (Fintype.card H) ∧
        cities t (Fintype.card H) ≤ envelope t ^ envelope t ∧
        (4 / 3 : ℝ) -
          (4 * height t (Fintype.card H) - 2 : ℕ) / cities t (Fintype.card H) ≤
            1 / (t : ℝ) := by
  have hk : 4 * width t + 8 ≤ 2 * colors t + 1 := by
    simp only [colors]
    omega
  rcases ThetaFrame.exists_wide_small (width t) (colors t) hk with
    ⟨H, instF, instD, σ, hwide, hrobust, hcard⟩
  letI : Fintype H := instF
  letI : DecidableEq H := instD
  have hsize := size_bound ht hcard
  have hHnonempty : Nonempty H := by
    have htips : (ThetaFrame.tips σ Finset.univ).Nonempty :=
      Finset.card_pos.mp (by rw [hwide.three]; omega)
    rcases htips with ⟨x, _⟩
    exact ⟨x.1⟩
  have hHpos : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr hHnonempty
  have hblock : 2 ≤ block t (Fintype.card H) := by
    simp only [block]
    have : 1 ≤ 2 * colors t + 1 := by omega
    nlinarith
  have hcolor : 32 ≤ 2 * colors t + 1 := by
    simp only [colors, width]
    omega
  have hproduct : 32 ≤ Fintype.card H * (2 * colors t + 1) := by
    simpa using Nat.mul_le_mul hHpos hcolor
  have h64block : 64 ≤ block t (Fintype.card H) := by
    simp only [block]
    nlinarith
  have h64 : 64 ≤ cities t (Fintype.card H) :=
    h64block.trans (by simp [cities])
  have herr := error_bound ht hblock
  exact ⟨H, instF, instD, σ, hwide, hrobust, h64, hsize, herr⟩

#print axioms exists_bounded

end ThetaSize
