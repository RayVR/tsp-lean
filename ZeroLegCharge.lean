import TriangleLeg
import TreeMetric

namespace HalfCuts

open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem zero_leg_of_two_hits (L : Multiset (Finset V))
    (A : Finset V) (a b c : V)
    (hzero : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0)
    (ha : a ∈ A) (hhits : 2 ≤ hits A a b c) :
    lengthSum L a b + lengthSum L a c = lengthSum L b c := by
  have hor : b ∈ A ∨ c ∈ A := by
    by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;> simp_all [hits]
  rcases hor with hb | hc
  · have hab := hzero a ha b hb
    have hba := hzero b hb a ha
    have h₁ := lengthSum_triangle L a b c
    have h₂ := lengthSum_triangle L b a c
    omega
  · have hac := hzero a ha c hc
    have hca := hzero c hc a ha
    have hbc := length_symm L b c
    have h₁ := lengthSum_triangle L a c b
    have h₂ := lengthSum_triangle L c a b
    omega

omit [Fintype V] in
/-- An even nonneutral potential on a zero leg contributes two error units. -/
theorem zero_even_charge {k : ℕ} (hk : 0 < k) (hke : Even k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) (a b c : V)
    (hzero : lengthSum L a b + lengthSum L a c = lengthSum L b c)
    (hqa : Even (q a)) (hna : ¬k ∣ q a) :
    2 ≤ triError k q (lengthSum L) a b c := by
  classical
  let D := lengthSum L
  let E := armError k q D a b + armError k q D a c + armError k q D b c
  obtain ⟨s, hs⟩ := hke
  obtain ⟨u, hu⟩ := hqa
  obtain ⟨v, hv⟩ := he b c
  have hab := arm_total hk q D a b (he a b)
  have hac := arm_total hk q D a c (he a c)
  have hbc := arm_total hk q D b c (he b c)
  have htotal : 4 ∣ E +
      ((D a b + q a + q b) + (D a c + q a + q c) + (D b c + q b + q c)) := by
    refine ⟨s * armPrice k q D a b + s * armPrice k q D a c +
      s * armPrice k q D b c, ?_⟩
    calc
      E + ((D a b + q a + q b) + (D a c + q a + q c) +
          (D b c + q b + q c)) =
          2 * k * armPrice k q D a b + 2 * k * armPrice k q D a c +
            2 * k * armPrice k q D b c := by dsimp [E]; omega
      _ = 4 * (s * armPrice k q D a b + s * armPrice k q D a c +
          s * armPrice k q D b c) := by rw [hs]; ring
  have hnon : 4 ∣
      (D a b + q a + q b) + (D a c + q a + q c) + (D b c + q b + q c) := by
    refine ⟨u + v, ?_⟩
    dsimp [D] at hzero hv ⊢
    omega
  have hE : 4 ∣ E := (Nat.dvd_add_left hnon).mp htotal
  by_contra hn
  have hlt : triError k q D a b c < 2 := lt_of_not_ge hn
  have hE_lt : E < 4 := by
    have hr : (E : ℝ) / 2 < 2 := by simpa [triError, E] using hlt
    exact_mod_cast (show (E : ℝ) < 4 by linarith)
  obtain ⟨w, hw⟩ := hE
  have hEz : E = 0 := by omega
  have habz : armError k q D a b = 0 := by dsimp [E] at hEz; omega
  have hacz : armError k q D a c = 0 := by dsimp [E] at hEz; omega
  have hbcz : armError k q D b c = 0 := by dsimp [E] at hEz; omega
  have hsmall : triError k q D a b c < 1 := by
    simp [triError, habz, hacz, hbcz]
  exact hna (zero_dist_neutral_of hk he hsmall hzero)

omit [Fintype V] in
/-- A marked vertex in a majority of one zero-distance class contributes two error units. -/
theorem tip_even_charge {k : ℕ} (hk : 0 < k) (hke : Even k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (X A : Finset V) (hsub : X ⊆ A)
    (hcharge : ∀ i ∈ X, Even (q i) ∧ ¬k ∣ q i)
    (hzero : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0)
    (a b c : V) (hA : 2 ≤ hits A a b c) (hX : 0 < hits X a b c) :
    2 ≤ triError k q (lengthSum L) a b c := by
  have hsym : ∀ i j, lengthSum L i j = lengthSum L j i := length_symm L
  by_cases ha : a ∈ X
  · exact zero_even_charge hk hke q L he a b c
      (zero_leg_of_two_hits L A a b c hzero (hsub ha) hA) (hcharge a ha).1 (hcharge a ha).2
  by_cases hb : b ∈ X
  · have hz := zero_even_charge hk hke q L he b a c
      (zero_leg_of_two_hits L A b a c hzero (hsub hb) (by simpa [hits, Nat.add_comm,
        Nat.add_left_comm] using hA)) (hcharge b hb).1 (hcharge b hb).2
    rw [show triError k q (lengthSum L) b a c =
      triError k q (lengthSum L) a b c by
        unfold triError
        rw [error_symm hsym b a]
        ring] at hz
    exact hz
  · have hc : c ∈ X := by
      unfold hits at hX
      simp [ha, hb] at hX
      by_contra hc
      simp [hc] at hX
    have hz := zero_even_charge hk hke q L he c a b
      (zero_leg_of_two_hits L A c a b hzero (hsub hc) (by simpa [hits, Nat.add_comm,
        Nat.add_left_comm] using hA)) (hcharge c hc).1 (hcharge c hc).2
    rw [show triError k q (lengthSum L) c a b =
      triError k q (lengthSum L) a b c by
        unfold triError
        rw [error_symm hsym c a, error_symm hsym c b]
        ring] at hz
    exact hz

#print axioms zero_even_charge
#print axioms tip_even_charge

end
end HalfCuts
