import ManyPairs.SixRates

/-!
# Sharp symmetric interval for edge rates

The octahedron meets all local tests below one sixth, but no even-state law exists.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

namespace EdgeSharp

set_option maxHeartbeats 2000000

abbrev Vertex := Bool × Fin 3
abbrev Edge := (Bool × Fin 3) ⊕ (Fin 3 × Bool)

def next (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def graph : Edge → Vertex × Vertex
  | .inl (s,i) => ((s,i),(s,next i))
  | .inr (i,d) => ((false,i),(true,if d then next i else next (next i)))

def exceptional : Edge := .inr (0,false)

def rate (n a : ℕ) : Edge → ℕ
  | .inl _ => n
  | .inr e => if Sum.inr e = exceptional then 2*n-a else a

def triangleAt : Vertex → Finset Edge
  | (s,0) => {.inl (s,0),.inl (s,2)}
  | (s,1) => {.inl (s,1),.inl (s,0)}
  | (s,2) => {.inl (s,2),.inl (s,1)}

def crossAt : Vertex → Finset Edge
  | (false,0) => {.inr (0,false),.inr (0,true)}
  | (false,1) => {.inr (1,false),.inr (1,true)}
  | (false,2) => {.inr (2,false),.inr (2,true)}
  | (true,0) => {.inr (2,true),.inr (1,false)}
  | (true,1) => {.inr (0,true),.inr (2,false)}
  | (true,2) => {.inr (1,true),.inr (0,false)}

def crosses : Finset Edge :=
  {.inr (0,false),.inr (0,true),.inr (1,false),.inr (1,true),
    .inr (2,false),.inr (2,true)}

def leftVertices : Finset Vertex := {(false,0),(false,1),(false,2)}

theorem graph_loopless : ∀ e, (graph e).1 ≠ (graph e).2 := by decide

local instance (f : Vertex → Bool) : Decidable (PathSubtour.Nonconstant f) := by
  unfold PathSubtour.Nonconstant
  infer_instance

theorem graph_quartic : Quartic graph := by
  constructor
  · rintro ⟨s,i⟩
    fin_cases s <;> fin_cases i <;> decide
  · exact (by decide)

theorem graph_six_cuts : SixCuts graph := by
  unfold SixCuts
  decide

theorem graph_card : 4 ≤ Fintype.card Vertex := by decide

theorem star_eq_parts (x : Vertex) :
    star graph x = triangleAt x ∪ crossAt x := by
  rcases x with ⟨s,i⟩
  fin_cases s <;> fin_cases i <;> decide

theorem triangleAt_subset_star (x : Vertex) : triangleAt x ⊆ star graph x := by
  rw [star_eq_parts]
  exact subset_union_left

theorem triangleAt_card (x : Vertex) : (triangleAt x).card = 2 := by
  rcases x with ⟨s,i⟩
  fin_cases s <;> fin_cases i <;> decide

theorem crossAt_card (x : Vertex) : (crossAt x).card = 2 := by
  rcases x with ⟨s,i⟩
  fin_cases s <;> fin_cases i <;> decide

theorem star_card (x : Vertex) : (star graph x).card = 4 := graph_quartic.degree x

theorem star_diff_triangleAt (x : Vertex) : star graph x \ triangleAt x = crossAt x := by
  rcases x with ⟨s,i⟩
  fin_cases s <;> fin_cases i <;> decide

theorem local_rate (n a : ℕ) (ha : 6*a < 2*n) (x : Vertex) :
    LocalParity (2*n) (rate n a) (star graph x) := by
  apply PairTriangle.join
      (B := triangleAt x) (z := ∑ e ∈ crossAt x, rate n a e)
  · rcases x with ⟨s,i⟩
    fin_cases s <;> fin_cases i <;>
      simp [PairTriangle,triangleAt,crossAt,rate,exceptional] <;> omega
  · rw [star_diff_triangleAt]
    rcases x with ⟨s,i⟩
    fin_cases s <;> fin_cases i <;>
      simp [PairTriangle,triangleAt,crossAt,rate,exceptional] <;> omega
  · exact triangleAt_subset_star x
  · exact triangleAt_card x
  · exact star_card x
  · rcases x with ⟨s,i⟩
    fin_cases s <;> fin_cases i <;>
      simp [crossAt,rate,exceptional] <;> omega

theorem border_left : border graph leftVertices = crosses := by decide

theorem exceptional_le_ordinary {X : Finset Edge} (hX : EvenState graph X) :
    (if exceptional ∈ X then 1 else 0) ≤
      ∑ e ∈ crosses.erase exceptional, if e ∈ X then 1 else 0 := by
  have h := even_inter_border hX leftVertices
  rw [border_left] at h
  by_cases he : exceptional ∈ X
  · simp only [if_pos he]
    by_contra hn
    have hz : (∑ e ∈ crosses.erase exceptional, if e ∈ X then 1 else 0) = 0 := by
      omega
    have hc : (crosses.erase exceptional ∩ X).card = 0 := by
      simpa [inter_comm] using hz
    have hi : X ∩ crosses = {exceptional} := by
      ext e
      simp only [mem_inter,mem_singleton]
      constructor
      · rintro ⟨heX,heC⟩
        by_contra hne
        have hm : e ∈ crosses.erase exceptional ∩ X :=
          mem_inter.mpr ⟨mem_erase.mpr ⟨hne,heC⟩,heX⟩
        rw [card_eq_zero.mp hc] at hm
        simp at hm
      · rintro rfl
        exact ⟨he,by decide⟩
    rw [hi] at h
    simp at h
  · simp [he]

theorem rate_bounds (n a : ℕ) (ha : 6*a < 2*n) (e : Edge) :
    a ≤ rate n a e ∧ rate n a e ≤ 2*n-a := by
  rcases e with e|e
  · simp [rate]
    omega
  · fin_cases e
    all_goals simp [rate,exceptional]; omega

theorem no_rate_law (n a : ℕ) (ha : 6*a < 2*n) :
    ¬ ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (2*n*q) → Finset Edge,
      (∀ i, EvenState graph (X i)) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * rate n a e := by
  rintro ⟨q,hq,X,hX,hcount⟩
  have hs := sum_le_sum fun i (_ : i ∈ univ) => exceptional_le_ordinary (hX i)
  rw [sum_comm] at hs
  simp_rw [hcount] at hs
  simp [crosses,exceptional,rate] at hs
  have hlt : 5*a < 2*n-a := by omega
  have hmul : 5*(q*a) < q*(2*n-a) := by
    calc
      5*(q*a) = q*(5*a) := by ring
      _ < q*(2*n-a) := (Nat.mul_lt_mul_left hq).mpr hlt
  have hs' : q*(2*n-a) ≤ 5*(q*a) := by omega
  exact (not_lt_of_ge hs' hmul)

theorem edge_rate_sharp (n a : ℕ) (hn : 0 < n) (ha : 6*a < 2*n) :
    (∀ e, (graph e).1 ≠ (graph e).2) ∧
    Quartic graph ∧ SixCuts graph ∧ 4 ≤ Fintype.card Vertex ∧
    0 < 2*n ∧
    (∀ e, a ≤ rate n a e ∧ rate n a e ≤ 2*n-a) ∧
    (∀ x, LocalParity (2*n) (rate n a) (star graph x)) ∧
    ¬ ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (2*n*q) → Finset Edge,
      (∀ i, EvenState graph (X i)) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * rate n a e := by
  exact ⟨graph_loopless,graph_quartic,graph_six_cuts,graph_card,by omega,
    rate_bounds n a ha,local_rate n a ha,no_rate_law n a ha⟩

#print axioms edge_rate_sharp

end EdgeSharp

end
end RailBridge.Paired
