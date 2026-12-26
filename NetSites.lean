import NetMargin

/-!
# Projection to each translated copy

Fit the graph at each city in a group of diameter two.
All support steps between different groups are long. The sum
of the projection prices pays for a tour in each copy.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

open CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    {g : ℕ → ℕ} {d B r s n a : ℕ}

private theorem stretch_cost {D b k : ℕ} {tag : Fin D → Option (PortName k)}
    {label : Fin D → V} {f : V → V → ℕ}
    {σ : Equiv.Perm (Fin D → Fin b)} {o : V} {S : Finset V}
    (hl : Function.Surjective label) (hx : SubtourFeasible x)
    (hS : ∑ v ∈ S, x o v = 1)
    (hd : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j l, f i l ≤ f i j + f j l) (hb : ∀ i j, f i j ≤ B)
    (hσ : ∀ i j, Nat.dist (i j).val (σ i j).val ≤ 2)
    (hy : SubtourFeasible (point σ o S x)) :
    objective (fun p q => (boxDist (stretch tag (site (4*B) label f)) p q : ℝ))
      (point σ o S x) ≤
      4 * ((Fintype.card (Fin D → Fin b) : ℝ) *
        (objective (fun i j => (f i j : ℝ)) x + 28*B)) := by
  have h := lift_cost hl hx hS hd hs ht
    (fun i j => show f i j ≤ 4*B by have := hb i j; omega) hσ
  let c (p q : (Fin D → Fin b) × V) := (boxDist (site (4*B) label f) p q : ℝ)
  have h₁ : objective c (point σ o S x) ≤
      (Fintype.card (Fin D → Fin b) : ℝ) *
        (objective (fun i j => (f i j : ℝ)) x + 28*B) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc] at h
    rwa [show (7:ℝ)*4 = 28 by norm_num] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4))
  rw [← objective_mul]
  apply HalfCuts.objective_mono hy
  intro i j
  dsimp only [c]
  exact_mod_cast (stretch_bounds tag (site (4*B) label f) i j).2

/-- A cover at one pair of scales gives the metric bound with an
additive allowance of one per base city. -/
theorem NetAt.base_tour [Nontrivial V] (H : NetAt d g r s n)
    (hg : ∀ t, ∃ N, ∀ m, N ≤ m → t ≤ g m) (hd : 0 < d)
    (hr : 3 ≤ r) (hra : r ≤ a) (hB : 0 < B)
    (ha : 64*B ≤ a) (hb : 256*B ≤ Fintype.card V)
    (hc : 64*d*r ≤ a) (hR : (a+2) * (112*B) + 2 ≤ r*s)
    (hD : Fintype.card V + Fintype.card (PortName (2*d)) < (r*s)^2)
    (o : V) (hx : SubtourFeasible x)
    (hu : ∀ i j, x i j = 0 ∨ x i j = 1 / (d : ℝ))
    {z : V → Bool} (hz : ∀ i j, z i = z j → x i j = 0)
    {f : V → V → ℕ} (fs : ∀ i j, f i j = f j i) (fd : ∀ i, f i i = 0)
    (fp : ∀ i j, i ≠ j → 0 < f i j) (ft : ∀ i j l, f i l ≤ f i j + f j l)
    (fb : ∀ i j, f i j ≤ B) :
    ∃ l, IsTour o l ∧ pathCost (fun i j => (f i j : ℝ)) o l o ≤
      4/3 * objective (fun i j => (f i j : ℝ)) x + Fintype.card V := by
  let D := (r*s)^2
  have hD' : 0 < D := by unfold D; omega
  obtain ⟨b₀,hb₀,hsize⟩ := site_count hg n ((a+2)*(4*(3*(4*B)))) D hD'
  let b := b₀*s
  have hs : 0 < s := Nat.pos_of_mul_pos_left (a := r) (by omega)
  have hbase : b₀ ≤ b := Nat.le_mul_of_pos_right _ hs
  have hb' := hb₀.trans hbase
  let I := Fin D → Fin b
  let W := PortSite (I × V) (2*d)
  have hi : Fintype.card I = b^D := by simp [I,Fintype.card_fun]
  have hm : 0 < Fintype.card I := by rw [hi]; positivity
  haveI : Nonempty I := Fintype.card_pos_iff.mp hm
  have hw : Fintype.card W = Fintype.card I * Fintype.card V *
      Fintype.card (PortName (2*d)) := by
    simp [W,PortSite,Fintype.card_prod]
  have hn : Fintype.card (PortName (2*d)) = 2*d-1+2*d := by
    simp [PortName,Fintype.card_sum]
  have hle : b^D ≤ Fintype.card W := by
    rw [hw,← hi]
    exact (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hmul : s ∣ Fintype.card W := by
    rw [hw,hi]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow (dvd_mul_left s b₀) hD'.ne') _) _
  obtain ⟨hw₁,hw₂,hw₃,hw₄,hw₅⟩ := hsize b hbase _ hle
  rw [mul_assoc (a+2),mul_assoc 4] at hw₅
  obtain ⟨label,tag,ht,htag,hzero⟩ := distance_axes o hD
  have hl : Function.Surjective label := fun v => (ht v).imp fun _ h => h.1
  obtain ⟨σ,hσ,hmove,horb⟩ := grid_cycle hb' D
  obtain ⟨S,_,_,hS⟩ := half_neighbors hx o hd hu
  let y := point σ o S x
  have hy : SubtourFeasible y := point_feasible hx hS horb
  have hyu (i j) : y i j = 0 ∨ y i j = 1 / (d : ℝ) := by
    unfold y point
    split
    · exact hu _ _
    exact .inl rfl
  have hyz (i j) (h : z i.2 = z j.2) : y i j = 0 := by simp [y,point,hz _ _ h]
  let u := stretch tag (site (n := b) (4*B) label f)
  have fb' (i j) : f i j ≤ 4*B := by have := fb i j; omega
  have hiu : Function.Injective u := by
    intro i j h
    apply site_injective (by omega : 0 < 4*B) hl fd fp fb'
    funext a
    have hh := congrFun h a
    unfold u stretch at hh
    split at hh <;> omega
  have hL (i j) : u i j < 4*(3*(4*B)*b) := by
    have := site_range (n := b) (a := label) (by omega : 0 < 4*B) fb' i j
    unfold u stretch
    split <;> omega
  have hstep (i j) (h : 0 < y i j) : (a+2) * boxDist u i j + 2 ≤ r*s := by
    refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (a+2) ?_) 2) hR
    have he := support_step (label := label) fb' hσ _ _ h
    exact (stretch_bounds tag _ i j).2.trans (by omega)
  let c (i j) := (f i j : ℝ)
  let C (i j : I × V) := 4*(a : ℝ)*price o c i j
  have ct (i j l) : c i l ≤ c i j + c j l := by unfold c; exact_mod_cast ft _ _ _
  have C₁ (i j) : C i j ≤ (((a+2 : ℕ) : ℝ)-2) * boxDist u i j := by
    rw [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]
    unfold C
    rw [mul_comm 4,mul_assoc]
    exact mul_le_mul_of_nonneg_left (stretch_price ht fd fs ft fb o i j) (by positivity)
  have C₂ (i j) : 0 ≤ C i j := mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have C₃ (i j l) : C i l ≤ C i j + C j l := by
    unfold C
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [price,← sum_add_distrib]
    exact sum_le_sum fun _ _ => ct _ _ _
  have C₄ (i j) : C i j ≤ (r : ℝ)*s := by
    apply le_trans (mul_le_mul_of_nonneg_left (projected_le_box hl fd fs ft fb o i j).2
      (by positivity : (0:ℝ) ≤ 4*a))
    have h₁ : 4*a*(2*B) ≤ r*s := by nlinarith
    exact_mod_cast h₁
  obtain ⟨l,hlo,hlc⟩ := H.project hd hr (by omega : r+2 ≤ a+2) hw₁ hw₂ hmul
    (Fintype.card_fin D) (by simpa only [Fintype.card_fin] using hw₃)
    (by simpa only [Fintype.card_fin] using hw₄)
    (by simpa only [Fintype.card_fin] using hw₅)
    hiu hL hy hyu (z := fun i => z i.2) hyz htag
    (stretch_gap hD' hB ht hzero fd fs fp ft fb hx.diag_zero hσ hmove)
    hstep C₁ C₂ C₃ C₄ (Classical.arbitrary I,o)
  unfold C at hlc
  rw [pathCost_const_mul] at hlc
  have hcost := stretch_cost (tag := tag) hl hx hS fd fs ft fb hσ hy
  have hobj : objective c x ≤ (B : ℝ) * Fintype.card V :=
    (HalfCuts.objective_mono hx (fun i j => show c i j ≤ (B : ℝ) by
      unfold c; exact_mod_cast fb i j)).trans_eq (HalfCuts.objective_const hx B)
  have hcount : 16 * Fintype.card W * r ≤ a * Fintype.card I * Fintype.card V := by
    rw [hw,hn]
    calc
      _ = (16*(2*d-1+2*d)*r) * Fintype.card I * Fintype.card V := by ring
      _ ≤ _ := by
        have : 16*(2*d-1+2*d)*r ≤ a :=
          (Nat.mul_le_mul_right r (by omega : 16*(2*d-1+2*d) ≤ 64*d)).trans hc
        gcongr
  have margin := net_margin (by exact_mod_cast hm : (0:ℝ) < Fintype.card I)
    (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast (show 2 ≤ a by omega) : (2:ℝ) ≤ a)
    (by exact_mod_cast (show 1 ≤ r by omega) : (1:ℝ) ≤ r) (by positivity) hobj
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hcount)
    (by positivity : (0:ℝ) ≤ Fintype.card W)
  classical
  by_contra! hgap
  have hlo' := price_lower ct (fun l hl => (hgap l hl).le) hlo
  apply (not_le_of_gt margin)
  refine le_trans (mul_le_mul_of_nonneg_left hlo' (by positivity : (0:ℝ) ≤ 4*a)) (hlc.trans ?_)
  push_cast
  gcongr

#print axioms NetAt.base_tour

end
end RailBridge.Layers
