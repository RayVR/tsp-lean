import PairedLevels
import ShoreSplitConversion
import ShorePrune
import SupportCycles

/-!
# A fractional cycle with a tight cut

A small cost on the triple projection gives a subtour point on edges of cost zero.
The specified cut has weight two.
The split argument counts the two shores together.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

omit [Fintype V] in
private theorem shore_depth_eq {A : Finset V} (L : Multiset (Finset V))
    (h : ∀ S ∈ L, S.Nonempty ∧ S ⊆ A) {r j : V} (hr : r ∉ A) (hj : j ∉ A) (i : V) :
    lengthSum L r i = lengthSum L j i := by
  induction L using Multiset.induction_on with
  | empty => rfl
  | cons S L ih =>
    have hS := (h S (Multiset.mem_cons_self _ _)).2
    have hrS : r ∉ S := fun he => hr (hS he)
    have hjS : j ∉ S := fun he => hj (hS he)
    rw [lengthSum_cons,lengthSum_cons,ih (fun T hT => h T (Multiset.mem_cons_of_mem hT))]
    simp only [across,hrS,hjS]

private theorem shore_split_budget
    (hu : TripleWeights U) (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (A : Finset V) (hA : 2 ≤ A.card) (hB : 2 ≤ Aᶜ.card)
    (hbudget : cutWeight (used U) A + 2 * objective (fun i j => (f i j : ℝ)) (used U) < 4)
    (M : Multiset (Finset V)) (b : V → ℕ) (k : ℕ)
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (hd : ∀ i j, f i j = 0 → lengthSum M i j ≤ b i + b j + k * across A i j) :
    M.card ≤ (∑ i, b i) + k := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < Aᶜ.card by omega)
  have hr' := mem_compl.mp hr
  have hz' : z ∉ Aᶜ := by simpa using hz
  let q := ∑ i, b i
  have hbq (i : V) : b i ≤ q := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨P,Q,hP,hQ,hPs,hQs,hPQ,hq⟩ := shore_split_conversion_with_copies A hA hB M hm q
  obtain ⟨L,c,hL,hLl,hLP,hcP,hc0,hLc,hc,hLf⟩ := shore_prune r A hr' P b hPs
    (fun i hi => (hbq i).trans (hq i hi r hr).1)
  obtain ⟨R,d,hR,hRl,hRQ,hdQ,hd0,hRd,hdr,hRf⟩ := shore_prune z Aᶜ hz' Q b hQs
    (fun j hj => (hbq j).trans (hq z hz j hj).2)
  let K := k + M.card + 2 * q
  have hd' (i j : V) (hij : f i j = 0) :
      lengthSum P i j + lengthSum Q i j ≤ b i + b j + K * across A i j := by
    have hh := hPQ i j
    have hg := hd i j hij
    rw [show K = k + (M.card + 2*q) by unfold K; omega, Nat.add_mul]
    omega
  have hf (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hij : f i j = 0) :
      lengthSum L i j ≤ c i + c j := by
    apply hLf i hi j hj
    have hv := hd' i j hij
    simp [across,hi,hj] at hv
    omega
  have hg (i) (hi : i ∈ Aᶜ) (j) (hj : j ∈ Aᶜ) (hij : f i j = 0) :
      lengthSum R i j ≤ d i + d j := by
    apply hRf i hi j hj
    have hv := hd' i j hij
    simp [across,mem_compl.mp hi,mem_compl.mp hj] at hv
    omega
  have hcross (i) (hi : i ∈ A) (j) (hj : j ∈ Aᶜ) (hij : f i j = 0) :
      lengthSum L r i + lengthSum R z j ≤ c i + d j + K := by
    have hl := hLc i hi
    have ht := hRd j hj
    rw [shore_depth_eq P hPs hr' (mem_compl.mp hj),length_symm P] at hl
    rw [shore_depth_eq Q hQs hz' (show i ∉ Aᶜ by simpa using hi)] at ht
    have hv := hd' i j hij
    simp [across,hi,mem_compl.mp hj] at hv
    omega
  have hsum := paired_level_budget hu f hfs A r hr' L c hL hLl hf Aᶜ z hz' R d hR hRl hg
    rfl hA hB hbudget hc hdr (show L.card ≤ K by unfold K; omega) (by unfold K; omega) hcross
  rw [sum_subset (subset_univ A) (fun i _ hi => hc0 i hi)] at hcP
  rw [sum_subset (subset_univ Aᶜ) (fun i _ hi => hd0 i hi)] at hdQ
  have hq' := sum_add_sum_compl A b
  unfold K q at hsum
  unfold q at hP hQ
  omega

/-- A small cost and a small cut give a fractional Hamiltonian cycle
of cost zero with a tight cut. -/
theorem TripleWeights.tight_shore
    (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (A : Finset V) (hA : A.Nonempty) (hB : A ≠ univ)
    (hbudget : cutWeight (used U) A + 2 * objective (fun i j => (f i j : ℝ)) (used U) < 4) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧ cutWeight x A = 2 ∧
      objective (fun i j => (f i j : ℝ)) x = 0 ∧ ∀ i j, 0 < f i j → x i j = 0 := by
  classical
  by_cases hsmall : A.card = 1 ∨ Aᶜ.card = 1
  · have hcut := hu.feasible.subtour A hA hB
    obtain ⟨x,hx,hz,hs⟩ := below_one hu hn f hfs (by linarith)
    refine ⟨x,hx,?_,hz,hs⟩
    rcases hsmall with h | h
    · obtain ⟨i,hi⟩ := card_eq_one.mp h
      rw [hi]
      exact hx.degree_two i
    · obtain ⟨i,hi⟩ := card_eq_one.mp h
      rw [← cutWeight_compl hx.symm,hi]
      exact hx.degree_two i
  let C := fun i j => f i j + across A i j
  have hCs (i j) : C i j = C j i := by
    simp only [C,across,hfs i j,ne_comm]
  have hex : ∃ x : V → V → ℝ, SubtourFeasible x ∧
      objective (fun i j => (C i j : ℝ)) x ≤ (2 : ℕ) := by
    by_contra! hp
    obtain ⟨M,b,k,_,hm,hdef,hd⟩ := priced_obstruction hn C 2 hCs hp
    have ha := card_pos.mpr hA
    have hb : 0 < Aᶜ.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by simpa using hB))
    apply (not_le_of_gt hdef)
    rw [Nat.mul_comm k 2]
    refine shore_split_budget hu f hfs A (by omega) (by omega) hbudget M b (2*k) hm ?_
    intro i j hij
    simpa [C,hij] using hd i j
  obtain ⟨x,hx,hxC⟩ := hex
  have hC : (fun i j => (C i j : ℝ)) =
      fun i j => (f i j : ℝ) + delta A i j := by
    funext i j
    simp [C,delta,across,apply_ite Nat.cast]
  rw [hC,objective_add,objective_delta hx.symm] at hxC
  norm_num at hxC
  have hcut := hx.subtour A hA hB
  have hnonneg := objective_nonneg_of_entries hx (fun i j => Nat.cast_nonneg (α := ℝ) (f i j))
  have hz : objective (fun i j => (f i j : ℝ)) x = 0 := by linarith
  exact ⟨x,hx,by linarith,hz,zero_price_support hx f hz⟩

#print axioms TripleWeights.tight_shore


end
end HalfCuts
