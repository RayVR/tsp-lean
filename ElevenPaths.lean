import ElevenAverage

/-!
# Two exterior paths for eleven rails

The first cap has step one. The last cap has step three.
Each path uses five rails. It uses the second and fourth rails in the opposite direction.
-/

namespace ElevenRails

open RailMixture Finset TSPRealTours

noncomputable section

variable {V : Type}

private theorem line_append (r : V) (c : V → V → ℝ) (A B : List V)
    (ha : A ≠ []) (hb : B ≠ []) :
    line c (A ++ B) =
      line c A + c (A.getLast?.getD r) (B.headD r) + line c B := by
  induction A with
  | nil => exact (ha rfl).elim
  | cons a A ih =>
    cases A with
    | nil =>
      obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hb
      simp [line]
    | cons b A =>
      rw [List.cons_append]
      have e := ih (by simp)
      rw [List.cons_append] at e
      simp only [List.cons_append, line, List.getLast?_cons_cons]
      rw [e]
      ring

private def five (L : I → List V) (a b g d e : I) : List V :=
  L a ++ (L b).reverse ++ L g ++ (L d).reverse ++ L e

private theorem five_ne (L : I → List V) (hl : ∀ i, L i ≠ []) (a b g d e : I) :
    five L a b g d e ≠ [] := by simp [five, hl]

private theorem five_head (r : V) (L : I → List V) (hl : ∀ i, L i ≠ [])
    (a b g d e : I) : (five L a b g d e).headD r = (L a).headD r := by
  simp only [five, List.append_assoc, List.headD_eq_head?, List.head?_append_of_ne_nil _ (hl _)]

private theorem five_last (r : V) (L : I → List V) (hl : ∀ i, L i ≠ [])
    (a b g d e : I) : (five L a b g d e).getLast?.getD r = (L e).getLast?.getD r := by
  rw [five, List.getLast?_append_of_ne_nil _ (hl _)]

private theorem five_line (r : V) (c : V → V → ℝ) (hc : ∀ x y, c x y = c y x)
    (L : I → List V) (hl : ∀ i, L i ≠ []) (a b g d e : I) :
    line c (five L a b g d e) =
      line c (L a) + line c (L b) + line c (L g) + line c (L d) + line c (L e) +
      c ((L a).getLast?.getD r) ((L b).getLast?.getD r) + c ((L b).headD r) ((L g).headD r) +
      c ((L g).getLast?.getD r) ((L d).getLast?.getD r) + c ((L d).headD r) ((L e).headD r) := by
  have hr (i : I) : (L i).reverse ≠ [] := by simp [hl]
  unfold five
  rw [line_append r c _ _ (by simp [hl]) (hl e),
      line_append r c _ _ (by simp [hl]) (hr d),
      line_append r c _ _ (by simp [hl]) (hl g),
      line_append r c _ _ (hl a) (hr b)]
  simp only [List.getLast?_append_of_ne_nil _ (hr _), List.getLast?_append_of_ne_nil _ (hl _),
    List.getLast?_reverse, List.headD_eq_head?, List.head?_reverse, line_reverse c hc]
  ring
private theorem five_perm (L : I → List V) (a b g d e : I) :
    (five L a b g d e).Perm ([a,b,g,d,e].flatMap L) := by
  have h := ((((List.Perm.refl (L a)).append (List.reverse_perm (L b))).append
    (List.Perm.refl (L g))).append (List.reverse_perm (L d))).append (List.Perm.refl (L e))
  simpa only [five, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using h

private theorem pair_info (r : V) (c : V → V → ℝ) (hc : ∀ x y, c x y = c y x)
    (L : I → List V) (hl : ∀ i, L i ≠ []) (hn : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hall : ∀ v, ∃ i, v ∈ L i) (a b g d e f h j k l : I)
    (hp : ([0,a,b,g,d,e,f,h,j,k,l] : List I).Nodup) :
    let J := five L a b g d e
    let K := five L f h j k l
    let H := fun i => (L i).headD r
    let D := fun i => (L i).getLast?.getD r
    (L 0 ++ J ++ K).Nodup ∧ (∀ v : V, v ∈ L 0 ++ J ++ K) ∧
      line c J + line c K = ((∑ i, line c (L i)) - line c (L 0)) +
      (c (H b) (H g) + c (H d) (H e) + c (H h) (H j) + c (H k) (H l)) +
      (c (D a) (D b) + c (D g) (D d) + c (D f) (D h) + c (D j) (D k)) := by
  let R : List I := [0,a,b,g,d,e,f,h,j,k,l]
  have hfin : R.toFinset = univ := eq_univ_of_card _ <| by
    rw [List.toFinset_card_of_nodup hp]
    rfl
  have hperm : (L 0 ++ five L a b g d e ++ five L f h j k l).Perm (R.flatMap L) := by
    have h₀ := ((List.Perm.refl (L 0)).append (five_perm L a b g d e)).append
      (five_perm L f h j k l)
    simpa only [R, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using h₀
  refine ⟨hperm.nodup_iff.mpr ?_, fun v => hperm.mem_iff.mpr ?_, ?_⟩
  · rw [List.nodup_flatMap]
    exact ⟨fun i _ => hn i, hp.pairwise_of_forall_ne (fun i _ j _ => hd i j)⟩
  · obtain ⟨i, hi⟩ := hall v
    exact List.mem_flatMap.mpr ⟨i, List.mem_toFinset.mp (hfin.symm ▸ mem_univ i), hi⟩
  · rw [five_line r c hc L hl, five_line r c hc L hl, ← hfin,
      List.sum_toFinset _ hp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- The cost of one edge along a cap with increment `d`. -/
def edge (c : V → V → ℝ) (d : I) (H : I → V) (i : I) : ℝ :=
  c (H i) (H (i+d))

/-- The two choices of a shortcut across the rail end. -/
def jump (c : V → V → ℝ) (d : I) (H N : I → V) (i : I) : ℝ :=
  c (N i) (H (i+d)) + c (N i) (H (i-d))

variable [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1400000 in
private theorem zero_split
    (c : V → V → ℝ) (hc : ∀ x y, c x y = c y x)
    (r : V) (m : ℝ) (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (L : I → List V) (hn : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hall : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length) :
    let H := fun i => (L i).headD r
    let D := fun i => (L i).getLast?.getD r
    let N := fun i => ((L i).drop 1).headD r
    let P := fun i => ((L i).reverse.drop 1).headD r
    let ℓ : ℝ := ((L 0).length - 1 : ℕ)
    (ℓ + 2) * m ≤ ℓ * skip c (L 0) + 2 * line c (L 0) +
      (ℓ + 2) * ((∑ i, line c (L i)) - line c (L 0)) +
      capTerm 1 (edge c 1 H) (jump c 1 H N) ℓ 0 +
      capTerm 3 (edge c 3 D) (jump c 3 D P) ℓ 0 := by
  intro H D N P ℓ
  let E := edge c 1 H
  let F := edge c 3 D
  let U := (∑ i, line c (L i)) - line c (L 0)
  have hl (i : I) : L i ≠ [] := by
    intro he
    have h := hL i
    simp [he] at h
  have info := pair_info r c hc L hl hn hd hall
  let J := five L 1 4 5 2 3
  let K := five L 10 7 6 9 8
  let J₀ := five L 5 2 1 4 3
  let K₀ := five L 6 9 10 7 8
  let J₁ := five L 1 9 8 5 4
  let K₁ := five L 10 2 3 6 7
  obtain ⟨nd, cov, cost⟩ := info 1 4 5 2 3 10 7 6 9 8 (by decide)
  obtain ⟨nd₀, cov₀, cost₀⟩ := info 5 2 1 4 3 6 9 10 7 8 (by decide)
  obtain ⟨nd₁, cov₁, cost₁⟩ := info 1 9 8 5 4 10 2 3 6 7 (by decide)
  have e : line c J + line c K = U + occupied 1 E 0 + occupied 3 F 0 := by
    change line c J + line c K = U +
      (c (H 2) (H 3) + c (H 4) (H 5) + c (H 6) (H 7) + c (H 8) (H 9)) +
      (c (D 6) (D 9) + c (D 1) (D 4) + c (D 7) (D 10) + c (D 2) (D 5))
    unfold J K
    rw [cost]
    simp only [U, H, D, hc]
    ring
  have e₀ : line c J₀ + line c K₀ + c (H 5) (H 6) = U + empty 1 E 0 + occupied 3 F 0 := by
    change _ = U + (c (H 1) (H 2) + c (H 3) (H 4) + c (H 5) (H 6) +
      c (H 7) (H 8) + c (H 9) (H 10)) +
      (c (D 6) (D 9) + c (D 1) (D 4) + c (D 7) (D 10) + c (D 2) (D 5))
    unfold J₀ K₀
    rw [cost₀]
    simp only [U, H, D, hc]
    ring
  have e₁ : line c J₁ + line c K₁ + c (D 4) (D 7) = U + occupied 1 E 0 + empty 3 F 0 := by
    change _ = U +
      (c (H 2) (H 3) + c (H 4) (H 5) + c (H 6) (H 7) + c (H 8) (H 9)) +
      (c (D 3) (D 6) + c (D 9) (D 1) + c (D 4) (D 7) + c (D 10) (D 2) + c (D 5) (D 8))
    unfold J₁ K₁
    rw [cost₁]
    simp only [U, H, D, hc]
    ring
  have ne := five_ne L hl
  have h₀ := rail_tour c hc r m hmin (L 0) J₀ K₀ (ne _ _ _ _ _) (ne _ _ _ _ _)
    nd₀ cov₀ 0 (Nat.zero_le _)
  have h₁ := rail_tour c hc r m hmin (L 0) J₁ K₁ (ne _ _ _ _ _) (ne _ _ _ _ _)
    nd₁ cov₁ (L 0).length (le_refl _)
  change m ≤ line c J₀ + line c K₀ + _ + _ at h₀
  change m ≤ line c J₁ + line c K₁ + _ + _ at h₁
  simp only [J₀, K₀, J₁, K₁, five_head r L hl, five_last r L hl, List.take_length,
    List.drop_length, List.reverse_nil, List.take_zero, List.drop_zero, link_nil] at h₀ h₁
  have h := splice_bound c hc r m hmin (L 0) J K (hL _) (ne _ _ _ _ _) (ne _ _ _ _ _)
    nd cov (empty 1 E 0 - occupied 1 E 0) (empty 3 F 0 - occupied 3 F 0)
    (by
      rw [e]
      simp only [J, K, five_last r L hl]
      unfold J₀ K₀ H at e₀
      linarith only [h₀, e₀])
    (by
      rw [e]
      simp only [J, K, five_head r L hl]
      unfold J₁ K₁ D at e₁
      linarith only [h₁, e₁])
  have hlen : (((L 0).length + 1 : ℕ) : ℝ) = ℓ + 2 := by
    unfold ℓ
    rw [Nat.cast_add, Nat.cast_sub (by have := hL 0; omega), Nat.cast_one]
    ring
  rw [hlen, e] at h
  simp only [J, K, five_head r L hl, five_last r L hl] at h
  apply h.trans_eq
  have hE : E 0 + E (0-1) = c (H 0) (H 1) + c (H 10) (H 0) := by rfl
  have hF : F 0 + F (0-3) = c (D 0) (D 3) + c (D 8) (D 0) := by rfl
  have hN : jump c 1 H N 0 = c (N 0) (H 1) + c (N 0) (H 10) := by rfl
  have hP : jump c 3 D P 0 = c (P 0) (D 3) + c (P 0) (D 8) := by rfl
  unfold capTerm
  rw [hE, hF, hN, hP]
  simp only [E, F, H, D, N, P, U, ℓ, hc]
  ring

/-- The same six paths cover the exterior at each translated split label.
The inequality holds for all symmetric costs. -/
theorem eleven_bound
    (c : V → V → ℝ) (hc : ∀ x y, c x y = c y x)
    (r : V) (m : ℝ) (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (L : I → List V) (hn : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hall : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length) :
    let H := fun i => (L i).headD r
    let D := fun i => (L i).getLast?.getD r
    let N := fun i => ((L i).drop 1).headD r
    let P := fun i => ((L i).reverse.drop 1).headD r
    let ℓ : I → ℝ := fun i => ((L i).length - 1 : ℕ)
    let B : ℝ := 11 + 2 * ∑ i, 1 / ℓ i
    B * m ≤ (B - 1) * ((∑ i, line c (L i)) +
      ((∑ i, edge c 1 H i) + ∑ i, edge c 3 D i) / 2) +
      (∑ i, skip c (L i)) + ((∑ i, jump c 1 H N i) + ∑ i, jump c 3 D P i) / 2 := by
  intro H D N P ℓ B
  have hl (i : I) : 0 < ℓ i := by
    unfold ℓ
    exact_mod_cast (show 0 < (L i).length - 1 by have := hL i; omega)
  apply eleven_average (fun i => line c (L i)) (fun i => skip c (L i))
    (edge c 1 H) (edge c 3 D) (jump c 1 H N) (jump c 3 D P) ℓ m hl
  intro i
  have h := zero_split c hc r m hmin (fun j => L (i+j)) (fun _ => hn _)
    (fun a b hab => hd _ _ (fun h => hab (add_left_cancel h)))
    (fun v => by
      obtain ⟨k, hk⟩ := hall v
      exact ⟨k - i, by simpa only [show i + (k - i) = k by abel] using hk⟩)
    (fun _ => hL _)
  have hs : (∑ j, line c (L (i+j))) = ∑ j, line c (L j) :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => line c (L j))
  dsimp only at h
  rw [hs] at h
  simpa only [capTerm, occupied, empty, edge, jump, H, N, D, P, ℓ,
    sub_eq_add_neg, zero_add, add_zero, ← add_assoc] using h

#print axioms eleven_bound


end

end ElevenRails
