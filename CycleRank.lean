import CycleMidpoint.DenseSet
import MarkedIsolation
import InteriorEdgeRank

/-!
# Component counts from weights on cycles

At a price threshold, contract the free edges after root deletion.
A color component with an incident edge of that color contains a cycle
when the root returns. In the other components a whole star lacks the color.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

/-- Each label with a color edge has a circuit of that color. Its vertices
other than the root all have that label. -/
theorem circuit_of_color (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {x : E → Bool} (hx : Parity g x) (o : V) (b : Bool) {W : Type} [DecidableEq W] (f : V → W)
    (hf : ∀ e ∈ color x b, f (interior g o e).1 = f (interior g o e).2)
    (v : V) (hv : (color x b ∩ star g (some v)).Nonempty) :
    ∃ X ⊆ color x b, Circuit g X ∧ ∀ w : V, some w ∈ vertices g X → f w = f v := by
  let A := (color x b).filter fun e =>
    ∃ w : V, e ∈ star g (some w) ∧ f w = f v
  have incident (e) (he : e ∈ color x b) (w : V) (hw : e ∈ star g (some w)) :
      e ∈ A ↔ f w = f v := by
    refine ⟨fun h => ?_,fun h => mem_filter.mpr ⟨he,w,hw,h⟩⟩
    obtain ⟨k,hk,hkv⟩ := (mem_filter.mp h).2
    have hxy := hf e he
    rw [star_iff hl] at hw hk
    rcases hg' : g e with ⟨_|i,_|j⟩ <;> simp [hg',interior] at hw hk hxy
    · exact (congrArg f (hw.symm.trans hk)).trans hkv
    · exact (congrArg f (hw.symm.trans hk)).trans hkv
    rcases hw with rfl|rfl <;> rcases hk with rfl|rfl <;> first
      | exact hkv
      | exact hxy.trans hkv
      | exact hxy.symm.trans hkv
  have ha : A.Nonempty := by
    obtain ⟨e,he⟩ := hv
    exact ⟨e,(incident e (mem_inter.mp he).1 v (mem_inter.mp he).2).mpr rfl⟩
  have heven : EvenState g A := by
    intro t
    let T : Option V → ZMod 2 := Option.elim' 0 fun w =>
      if f w = f v then t (some w) + t none else 0
    refine Eq.trans ?_ (even_color hx hg b T)
    have eq : A = (color x b).filter (· ∈ A) := by
      have hsub : A ⊆ color x b := filter_subset _ _
      rw [filter_mem_eq_inter,inter_eq_right.mpr hsub]
    conv => lhs; rw [eq,sum_filter]
    refine sum_congr rfl fun e he => ?_
    have hi := incident e he
    have heq := hf e he
    simp only [star_iff hl] at hi
    rcases h : g e with ⟨_|i,_|j⟩
    · exact (hl e (by simp [h])).elim
    · simp only [hi j (by simp [h])]
      simp [T,Option.elim',add_comm]
    · simp only [hi i (by simp [h])]
      simp [T,Option.elim']
    simp only [hi i (by simp [h])]
    simp only [interior,h] at heq
    by_cases hk : f j = f v <;> simp [T,Option.elim',heq,hk]
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  obtain ⟨X,hX,hc⟩ := contains_circuit ha heven
  refine ⟨X,hX.trans (filter_subset _ _),hc,fun w hw => ?_⟩
  obtain ⟨e,he⟩ := (vertex_iff hl).mp (vertices_mono hX hw)
  exact (incident e (mem_filter.mp (mem_inter.mp he).1).1 w (mem_inter.mp he).2).mp
    (mem_inter.mp he).1

#print axioms circuit_of_color

variable {Q : Finpartition (univ : Finset V)} {r : Finset V → V}
    {z : Finset V → ℝ}

/-- Bound the sum of the deficits of two families of circuits.
Circuits in one family use disjoint parts. Circuits in different
families have no common edge. Each circuit can include the root. -/
def CircuitPackingBound (g : E → Option V × Option V)
    (Q : Finpartition (univ : Finset V)) (z : Finset V → ℝ) (s : ℝ) : Prop :=
  ∀ (J : Bool → Finset V) (X : Bool → V → Finset E),
      (∀ b j, j ∈ J b → Circuit g (X b j) ∧ (∑ B ∈
        (vertices g (X b j)).eraseNone.image Q.part, z B) < 1) →
      (∀ b, ∀ j ∈ J b, ∀ k ∈ J b, j ≠ k →
        Disjoint ((vertices g (X b j)).eraseNone.image Q.part)
          ((vertices g (X b k)).eraseNone.image Q.part)) →
      (∀ j ∈ J false, ∀ k ∈ J true, Disjoint (X false j) (X true k)) →
      (∑ b, ∑ j ∈ J b, (1 - ∑ B ∈ (vertices g (X b j)).eraseNone.image Q.part, z B)) ≤ s

/-- Each deficit comes from a circuit. In one color these circuits meet
disjoint sets of parts. Opposite colors use disjoint sets of edges. -/
theorem labels_of_circuits (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {x : E → Bool} (hx : Parity g x) (o : V) (f : Bool → V → V)
    (hf : ∀ b e, e ∈ color x b → f b (interior g o e).1 = f b (interior g o e).2)
    (hq : ∀ b, ∀ B ∈ Q.parts, ∀ v ∈ B, f b v = f b (r B))
    (hz : ∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) {s : ℝ}
    (hc : CircuitPackingBound g Q z s) :
    (∑ b, ((univ.image (f b)).card : ℝ)) ≤
      (∑ b, ∑ B ∈ Q.parts, if (color x b ∩ star g (some (r B))).Nonempty then z B else 1) +
        s := by
  let c b B := if (color x b ∩ star g (some (r B))).Nonempty then z B else 1
  have hcz (b B) (hB : B ∈ Q.parts) : z B ≤ c b B := by
    unfold c
    split
    · exact le_rfl
    exact (hz B hB).2
  have hcn (b B) (hB : B ∈ Q.parts) := (hz B hB).1.trans (hcz b B hB)
  let S (b) (j : V) := Q.parts.filter fun B => f b (r B) = j
  have mem (b v) : Q.part v ∈ S b (f b v) := by
    have hm := Q.part_mem.mpr (mem_univ v)
    exact mem_filter.mpr ⟨hm,(hq b _ hm _ (Q.mem_part_self.mpr (mem_univ v))).symm⟩
  let cost (b j) := ∑ B ∈ S b j, c b B
  let J b := (univ.image (f b)).filter fun j => cost b j < 1
  let parts (X : Finset E) := (vertices g X).eraseNone.image Q.part
  have pick (b j) (hj : j ∈ J b) : ∃ X, Circuit g X ∧ X ⊆ color x b ∧ parts X ⊆ S b j := by
    obtain ⟨hm,hlt⟩ := mem_filter.mp hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hm
    have h : (color x b ∩ star g (some (r (Q.part v)))).Nonempty := by
      by_contra h
      have hh := single_le_sum (f := c b) (fun B hB => hcn b B (mem_filter.mp hB).1) (mem b v)
      exact (not_le.mpr hlt) (by simpa only [cost,c,if_neg h] using hh)
    obtain ⟨X,hs,hX,he⟩ := circuit_of_color hg hl hx o b (f b) (hf b) _ h
    refine ⟨X,hX,hs,?_⟩
    intro B hB
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hB
    rw [← (mem_filter.mp (mem b v)).2,← he w (mem_eraseNone.mp hw)]
    exact mem b w
  choose! X hX using pick
  have bound (b j) (hj : j ∈ J b) : (∑ B ∈ parts (X b j), z B) ≤ cost b j := by
    have hsub := (hX b j hj).2.2
    exact (sum_le_sum fun B hB => hcz b B (mem_filter.mp (hsub hB)).1).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun B hB _ => hcn b B (mem_filter.mp hB).1)
  have hpack := hc J X (fun b j hj =>
    ⟨(hX b j hj).1,(bound b j hj).trans_lt (mem_filter.mp hj).2⟩) (by
      intro b j hj k hk hne
      refine disjoint_left.mpr fun B hj' hk' => hne ?_
      exact (mem_filter.mp ((hX b j hj).2.2 hj')).2.symm.trans
        (mem_filter.mp ((hX b k hk).2.2 hk')).2) (by
      intro j hj k hk
      refine disjoint_left.mpr fun e he he' => ?_
      have h₁ := (hX false j hj).2.1 he
      have h₂ := (hX true k hk).2.1 he'
      simp [color] at h₁ h₂
      simp [h₂] at h₁)
  refine le_trans ?_ (add_le_add le_rfl hpack)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  have hsum : (∑ j ∈ univ.image (f b), cost b j) = ∑ B ∈ Q.parts, c b B := by
    simp only [cost,S,sum_filter]
    rw [sum_comm]
    have hall (B) : f b (r B) ∈ univ.image (f b) := mem_image_of_mem _ (mem_univ _)
    simp only [sum_ite_eq,hall,if_true]
  change _ ≤ (∑ B ∈ Q.parts, c b B) + _
  rw [← hsum,← sub_le_iff_le_add']
  have hid : ((univ.image (f b)).card : ℝ) = ∑ _ ∈ univ.image (f b), (1:ℝ) := by simp
  rw [hid,← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum (s := J b) fun j hj =>
    sub_le_sub_left (bound b j hj) 1)
  simp only [J,sum_filter]
  exact sum_le_sum fun j _ => by split <;> linarith

#print axioms labels_of_circuits

variable {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}

omit [Fintype V] in
theorem two_labels (v : V) (a : E) (ha : a ∈ star g (some v))
    (t : ℝ) (ht : t ≤ 1) (y : E → Bool) :
    (∑ b, if (color y b ∩ star g (some v)).Nonempty then t else 1) ≤
      2*t + (1-t) * (if ∀ e ∈ star g (some v), y e = y a then 1 else 0) := by
  have hy : (color y (y a) ∩ star g (some v)).Nonempty :=
    ⟨a,mem_inter.mpr ⟨by simp [color],ha⟩⟩
  rw [Fintype.sum_bool]
  by_cases h : ∀ e ∈ star g (some v), y e = y a
  · rw [if_pos h]
    cases h₀ : y a <;> rw [h₀] at hy <;> rw [if_pos hy] <;> split <;> linarith
  rw [if_neg h]
  push_neg at h
  obtain ⟨e,he,hne⟩ := h
  have hh : (color y (y e) ∩ star g (some v)).Nonempty :=
    ⟨e,mem_inter.mpr ⟨by simp [color],he⟩⟩
  cases h₁ : y a <;> cases h₂ : y e <;> simp only [h₁,h₂] at hh hy hne
  all_goals first | contradiction | rw [if_pos hy,if_pos hh]; linarith

/-- The two colors cost twice the part weight. A monochrome representative
can add the remaining fraction to one color. Subtract one label per color. -/
theorem rank_of_circuit_weights (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (o : V) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : ∀ i, Parity g (x i)) (a : V → E) (ha : ∀ v, a v ∈ star g (some v))
    (m : V → ℝ)
    (hm : ∀ v, (∑ i, if ∀ e ∈ star g (some v), x i e = x i (a v) then p i else 0) ≤ m v)
    (hz : ∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1)
    {s : ℝ} (hc : CircuitPackingBound g Q z s)
    (f : I × Bool → V → V)
    (hf : ∀ i e, e ∈ color (x i.1) i.2 → f i (interior g o e).1 = f i (interior g o e).2)
    (hq : ∀ i, ∀ B ∈ Q.parts, ∀ v ∈ B, f i v = f i (r B)) :
    (∑ i, p i.1 * (((univ.image (f i)).card - 1 : ℕ) : ℝ)) ≤
      (∑ B ∈ Q.parts, (2 * z B + (1 - z B) * m (r B))) + s - 2 := by
  let M (i : I) (v : V) := ∀ e ∈ star g (some v), x i e = x i (a v)
  let t (i : I) (B : Finset V) :=
    2*z B + (1-z B) * (if M i (r B) then 1 else 0)
  have hrow (i : I) : (∑ b : Bool, (((univ.image (f (i,b))).card - 1 : ℕ) : ℝ)) ≤
      (∑ B ∈ Q.parts, t i B) + s - 2 := by
    have hsum := labels_of_circuits hg hl (hx i) o (fun b => f (i,b))
      (fun b => hf (i,b)) (fun b => hq (i,b)) hz hc
    rw [sum_comm (s := univ) (t := Q.parts)] at hsum
    have ht := hsum.trans (add_le_add (sum_le_sum fun B hB =>
      two_labels (r B) _ (ha _) _ (hz B hB).2 (x i)) le_rfl)
    have hpos (b : Bool) : 1 ≤ (univ.image (f (i,b))).card :=
      card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ o)⟩
    simp only [Nat.cast_sub (hpos _),Nat.cast_one,sum_sub_distrib,sum_const,
      card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
    exact sub_le_sub ht le_rfl
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hp i)).trans ?_
  conv_lhs => simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hs,one_mul]
  refine sub_le_sub (add_le_add ?_ le_rfl) le_rfl
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun B hB => ?_
  simp only [t,mul_add,sum_add_distrib,← sum_mul,hs,one_mul]
  refine add_le_add le_rfl ?_
  have heq (i) : p i * ((1 - z B) * (if M i (r B) then 1 else 0)) =
      (1 - z B) * (if M i (r B) then p i else 0) := by split <;> ring
  simp only [heq,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hm _) (sub_nonneg.mpr (hz B hB).2)

#print axioms rank_of_circuit_weights
end
end RailBridge.Paired
