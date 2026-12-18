import DenominatorDescent
import IntervalPrice
import PerimeterCharge
import FoldedPrices
import ResidueLayers
import StrictGap

/-!
# A lower bound on the ratio of gap to denominator

The distance of each leaf price to one of the two parity classes is small
when the split count and the total error are small.
A common threshold gives a residual cost between four thirds and two.
The error at each triple pays for a share of its residual cost.
The total charge exceeds the error budget.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- For one parity interval, the width, the split count and the triangle errors satisfy a common lower bound. -/
theorem folded_error_lower
    (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (g : ℕ) (hg : L.card + (∑ v, q v) + g = k * ((L.card + ∑ v, q v) ⌈/⌉ k))
    (hgap : g < k) (hlarge : ∀ S ∈ L, large S)
    (hdiam : ∀ i j, lengthSum L i j + k ≤ L.card + g)
    (W : ℕ) (hside : (∀ i, residue (2*k) (q i) ≤ W) ∨
      (∀ i, k ≤ W + residue (2*k) (q i))) :
    6 * (k : ℝ) ≤ 2 * (L.card + (g:ℝ) + W) + 3 * weigh U (triError k q (lengthSum L)) := by
  by_contra! hcrit
  have hbase := two_periods hu hn hk L q hL he hbad
  have h2 : 2*k ≤ L.card + g := by omega
  have h2r : 2*(k : ℝ) ≤ L.card + (g : ℝ) := by exact_mod_cast h2
  let E := weigh U (triError k q (lengthSum L))
  have hE : 0 ≤ E := error_nonneg hu k q _
  have hwr : (L.card : ℝ) + g + W < 3 * k := by
    dsimp only [E] at hE
    linarith
  have hw : L.card + g + W < 3*k := by exact_mod_cast hwr
  obtain ⟨a,ha,hs,hpar,R,hr,hcard,heq⟩ :=
    exists_common_threshold_price hk (show W < k by omega) q hside
  have hsum := constant_threshold_sum q _ hk a ha rfl
    (threshold_sum_add_two_le hu hn hk q L hL he hbad) R hr heq (by omega)
  obtain ⟨f,_,hlo,hhi,_,_,hc⟩ := centered_residual hu hn hk q L hL he hbad
    g hg hgap hlarge a ha hpar hsum
  let s := fun i => (q i : ℝ) - k * (thresholdPrice k q a i : ℝ)
  let H := (L.card : ℝ) + g - k
  have hH (i j) : (lengthSum L i j : ℝ) ≤ H := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast hdiam i j
  have hW (i) : -(W:ℝ) ≤ s i ∧ s i ≤ (W:ℝ) := by
    have h1 := Nat.cast_le (α := ℝ) |>.mpr (hs i).1
    have h2 := Nat.cast_le (α := ℝ) |>.mpr (hs i).2
    push_cast at h1 h2
    unfold s
    constructor <;> linarith
  have hshort : (W:ℝ) + E < k := by
    dsimp only [E] at *
    linarith only [h2r,hE,hcrit]
  have hlong : H + W + E < 2*k := by
    dsimp only [H,E] at *
    linarith only [hE,hcrit]
  have hcap := adjusted_leaf_cap hu L q s f hhi hc W (H+W) (fun j => (hW j).1)
    (fun i j => add_le_add (hH i j) (hW i).2)
    (by dsimp only [E] at *; linarith only [hshort,hE])
    ((add_le_add le_rfl (show E/3 ≤ E by linarith only [hE])).trans_lt hlong)
  have hHpos : 0 ≤ H := by unfold H; linarith
  have hp := residual_error_bound hu k q (lengthSum L) f s hc (H+W+E)
    (by positivity) (fun i j _ => add_le_add (add_le_add (hH i j) (hW i).2) (hcap j))
  have ht : 0 < 3 * (2*k - (H+W+E)) := by linarith
  have htotal := (mul_lt_mul_of_pos_left hlo ht).trans_le hp
  dsimp only [H,E] at htotal
  linarith only [hcrit,htotal]

/-- Each violation has a gap above three quarters of a period.
Descent gives a stronger bound at the first denominator with a violation. -/
theorem split_gap_ratio (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ)) :
    let g := k * ((L.card + ∑ v, q v) ⌈/⌉ k) - (L.card + ∑ v, q v)
    20*(k:ℝ) + 6 * totalSpare U L < L.card + 29*(g:ℝ) ∧
      36*(k:ℝ) + 2*totalSpare U L < 7*L.card + 27*(g:ℝ) ∧ 3*k < 4*g ∧
      (Denominator (k-1) (used U) → 12*k < 3*L.card + 7*g) := by
  intro g
  have hlarge (S) (hS : S ∈ L) := (hm _ hS).1
  have hL (S) (hS : S ∈ L) := (hlarge S hS).proper
  have hbound := strict_gap hu hn hk r L q hm hl he hbad
  obtain ⟨_,hdiam,_⟩ := branch_obstruction hu.feasible hk r L q
    (fun S hs => ⟨(hL S hs).1,(hm S hs).2⟩) hl he hbad
  have h2 : 2*k ≤ L.card + g := hbound.2.2.1
  have hgap : g < k := hbound.2.2.2.2
  have hn4 : 4 ≤ Fintype.card V := by
    obtain ⟨S,hS⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < L.card by omega)
    have ha := (hlarge _ hS).1
    have hb := (hlarge _ hS).2
    have hc := card_add_card_compl S
    omega
  have hcount := (ceilDiv_le_iff_le_mul hk).mp (le_refl ((L.card + ∑ v, q v) ⌈/⌉ k))
  haveI : Nonempty V := ⟨r⟩
  obtain ⟨i,_,hmin⟩ := exists_min_image univ (fun v => residue k (q v)) univ_nonempty
  let d := residue k (q i)
  have hmin' := minimum_residue_bound hu hn4 hk L q hlarge hl he d (fun j => hmin j (mem_univ _))
  let W := L.card + g - 2*k + d
  have hside : (∃ j, residue (2*k) (q j) = d ∧ ∀ v, residue (2*k) (q v) ≤ W) ∨
      (∃ j, k = residue (2*k) (q j) + d ∧ ∀ v, k ≤ W + residue (2*k) (q v)) := by
    have hres : d = min (residue (2*k) (q i)) (k - residue (2*k) (q i)) :=
      residue_eq_folded hk q i
    have hle := folded_residue_le hk q i
    by_cases hi : residue (2*k) (q i) ≤ k - residue (2*k) (q i)
    · refine Or.inl ⟨i,by omega,?_⟩
      intro v
      have hs := threshold_spread hu hn hk q L hL he hbad v i
      change 2*k + _ ≤ L.card + g + _ at hs
      unfold W
      omega
    refine Or.inr ⟨i,by omega,?_⟩
    intro v
    have hs := threshold_spread hu hn hk q L hL he hbad i v
    change 2*k + _ ≤ L.card + g + _ at hs
    unfold W
    omega
  have hp := folded_error_lower hu hn hk q L hL he hbad g (Nat.add_sub_of_le hcount)
    hgap hlarge hdiam W (hside.imp (fun ⟨_,_,h⟩ => h) (fun ⟨_,_,h⟩ => h))
  have ht := triangle_budget hu hk q L he hbad
  change _ + _ + (L.card:ℝ) < 3*(g:ℝ) at ht
  have hW : (W:ℝ) + 2*k = L.card + (g:ℝ) + d := by
    exact_mod_cast (show W + 2*k = L.card + g + d by unfold W; omega)
  have hmain : 20*(k:ℝ) + 6 * totalSpare U L < L.card + 29*(g:ℝ) := by
    linarith only [hp,hW,ht,hmin']
  let u := L.card + g - 2*k
  let R := 3*(g:ℝ) - L.card
  have hS := totalSpare_nonneg hu L hlarge
  have hbudget : 6*(k:ℝ) + totalSpare U L ≤ 6*W + R ∧
      (Denominator (k-1) (used U) → k ≤ W) := by
    by_cases hw : u + d < k
    · let M := (L.card + ∑ i, q i) ⌈/⌉ k
      have hgoal : k*M = (∑ v, q v) + 2*k + u := by
        have hg : L.card + (∑ v, q v) + g = k*M := Nat.add_sub_of_le hcount
        unfold u
        omega
      have hmix (a : ℕ) (ha : a < k)
          (hmx : (∑ i, thresholdPrice k q a i) + 2 = M) :
          ∀ i j, thresholdPrice k q a i % 2 = thresholdPrice k q a j % 2 :=
        (HalfCuts.TripleWeights.price_residual hu hn hk q L hL he hbad _
          (thresholdPrice_pair hk q (lengthSum L) he ha) hmx).1
      obtain ⟨a,ha,_,⟨z,hz⟩,hpar,hsum⟩ := exists_centered_threshold hk q hw hgoal
        (threshold_sum_add_two_le hu hn hk q L hL he hbad) hmix hside
      obtain ⟨f,hfs,_,hhi,hlow,hcost,hc⟩ := centered_residual hu hn hk q L hL he hbad
        g (Nat.add_sub_of_le hcount) hgap hlarge a ha hpar hsum
      have hq : k*(∑ v, thresholdPrice k q a v) = (∑ v, q v) + u := by
        rw [← hsum,Nat.mul_add,mul_comm k 2] at hgoal
        omega
      obtain ⟨hx,hraw⟩ := interval_price_bound hu hn k L q (thresholdPrice k q a)
        f hfs hhi hlow u d hq z hz hc
      constructor
      · change 6*(k:ℝ) + totalSpare U L ≤ 6*((u+d:ℕ):ℝ) + (3*(g:ℝ) - L.card)
        rw [Nat.cast_add]
        linear_combination hx + hcost
      intro hden
      have hg4 : 4 ≤ g := hbound.1
      have hpred : k-1+1 = k := by omega
      apply False.elim
      refine denominator_descent hu.feasible hn L hL (show 0 < k-1 by omega)
        (thresholdPrice k q a) q f he ?_ ?_ ?_ hhi hden
      · intro i j
        rw [Nat.even_iff]
        have := hpar i j
        omega
      · intro i j
        rw [hpred]
        exact (hraw i j).trans (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (show u+d ≤ k-1 by omega))) _)
      rw [hpred,hq]
      unfold u
      omega
    · have hkW : k ≤ W := le_of_not_gt hw
      refine ⟨?_,fun _ => hkW⟩
      have hkW' : (k:ℝ) ≤ W := by exact_mod_cast hkW
      unfold R
      linarith only [hkW',ht,error_nonneg hu k q (lengthSum L)]
  have hinter : 36*(k:ℝ) + 2*totalSpare U L < 7*L.card + 27*(g:ℝ) := by
    unfold R at hbudget
    linarith only [hbudget.1,hmin',ht,hW]
  refine ⟨hmain,hinter,?_,?_⟩
  have hh : 3*(k:ℝ) < 4*(g:ℝ) := by
    linarith only [hinter,hS,ht,error_nonneg hu k q (lengthSum L)]
  · exact_mod_cast hh
  intro hden
  have hdesc : (k:ℝ) ≤ W := by exact_mod_cast hbudget.2 hden
  have hlast : 12*(k:ℝ) < 3*L.card + 7*(g:ℝ) := by
    linarith only [hdesc,hW,hmin',ht]
  exact_mod_cast hlast

#print axioms folded_error_lower
#print axioms split_gap_ratio


end
end HalfCuts
