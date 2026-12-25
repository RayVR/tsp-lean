import PairCharges

/-!
# State prices in an exchange of two rows

Exchange an even set of edges on which the rows differ. At each
vertex with an agreement, the rows keep or exchange their local states.
Only vertices with four differences can change the sum of the prices.
At each such vertex both rows have the same price before the exchange
and the same price after it.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {C : V → (E → Bool) → ℝ}
    {x x' Y : E → Bool}

omit [Fintype V] [DecidableEq E] in
private theorem exchange_star (hg : Quartic g) (hx : Parity g x) (hx' : Parity g x')
    (hy : Parity g Y) (hs : ∀ d, Y d = true → x d ≠ x' d) (v : V)
    (ha : ¬ ∀ i ∈ star g v, x i ≠ x' i) :
    (∀ i ∈ star g v, Y i = false) ∨ (∀ i ∈ star g v, Y i = (x i ^^ x' i)) := by
  let A i := x i ^^ x' i
  let B i := A i ^^ Y i
  have hB : Parity g B := (hx.xor hx').xor hy
  have hsum : (∑ i ∈ star g v, (Y i).toNat) + (∑ i ∈ star g v, (B i).toNat) =
      ∑ i ∈ star g v, (A i).toNat := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    exact (show ∀ a b c : Bool, (c = true → a ≠ b) →
      c.toNat + ((a ^^ b) ^^ c).toNat = (a ^^ b).toNat by decide) _ _ _ (hs i)
  have hlt : (∑ i ∈ star g v, (A i).toNat) < 4 := by
    push_neg at ha
    obtain ⟨d,hd,he⟩ := ha
    rw [← hg.degree v]
    calc
      _ < ∑ _i ∈ star g v, 1 := sum_lt_sum
        (fun i _ => by cases A i <;> decide) ⟨d,hd,by simp [A,he]⟩
      _ = _ := by simp
  obtain ⟨a,h₁⟩ := hy v
  obtain ⟨b,h₂⟩ := hB v
  have he : (∑ i ∈ star g v, (Y i).toNat) = 0 ∨ (∑ i ∈ star g v, (B i).toNat) = 0 := by
    omega
  rcases he with he|he
  · left
    intro i hi
    simpa using sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp he i hi
  right
  intro i hi
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he i hi
  exact (show ∀ a b : Bool, (a ^^ b).toNat = 0 → b = a by decide) (A i) (Y i) hz

namespace PairCharges

variable (P : PairCharges g u C)

include P

omit [Fintype V] in
theorem local_price (v : V) (hx : Parity g x) (hx' : Parity g x') (b : Bool)
    (he : ∀ d ∈ star g v, x d = (x' d ^^ b)) : C v x = C v x' := by
  have hm (i : Fin 4) : P.d v i ∈ star g v := P.star_eq v ▸ mem_image_of_mem _ (mem_univ i)
  rw [P.read _ _ hx,P.read _ _ hx']
  refine sum_congr rfl fun j _ => ?_
  rw [he _ (hm 0),he _ (hm j.succ)]
  simp [diff]

/-- Only the four-difference vertices can increase the total price.
The price test at those vertices uses just one of the two rows. -/
theorem exchange_price (hg : Quartic g) (hx : Parity g x) (hx' : Parity g x')
    (hy : Parity g Y) (hs : ∀ d, Y d = true → x d ≠ x' d) :
    let F := univ.filter fun v => ∀ i ∈ star g v, x i ≠ x' i
    (∑ v, C v (fun d => x d ^^ Y d)) + (∑ v, C v (fun d => x' d ^^ Y d)) =
      (∑ v, C v x) + (∑ v, C v x') + 2 * ∑ v ∈ F, (C v (fun d => x d ^^ Y d) - C v x) := by
  dsimp only
  rw [sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split
  next h =>
    have ha := P.local_price v hx' hx true (fun i hi =>
      (show ∀ a b : Bool, a ≠ b → b = (a ^^ true) by decide) _ _ (h i hi))
    have hb := P.local_price v (hx'.xor hy) (hx.xor hy) true (fun i hi =>
      (show ∀ a b c : Bool, a ≠ b → (b ^^ c) = ((a ^^ c) ^^ true) by decide)
        _ _ _ (h i hi))
    rw [ha,hb]
    ring
  next h =>
    rw [mul_zero,add_zero]
    rcases exchange_star hg hx hx' hy hs v h with hn|hn
    · exact congrArg₂ (· + ·) (P.local_price v (hx.xor hy) hx false (fun i hi => by rw [hn i hi]))
        (P.local_price v (hx'.xor hy) hx' false (fun i hi => by rw [hn i hi]))
    rw [add_comm (C v x)]
    exact congrArg₂ (· + ·)
      (P.local_price v (hx.xor hy) hx' false (fun i hi => by simp [hn i hi]))
      (P.local_price v (hx'.xor hy) hx false (fun i hi => by
        rw [hn i hi]
        cases x i <;> cases x' i <;> rfl))

#print axioms exchange_price

end PairCharges
end
end RailBridge.Paired
