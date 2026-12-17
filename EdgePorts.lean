import GlobalPorts
import SparseCutEdges

namespace TourDecomposition.EdgePorts
open Finset TreeBalance TSPRealTours SelectedCutTours SparseCutEdges

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "PortPair" => Finset V × Finset V

/-- Finite sets with a maximum of `s` vertices. -/
def smallSets : ℕ → Finset (Finset V)
  | 0 => {∅}
  | s + 1 => (smallSets s).biUnion fun t => insert t (univ.image fun v => insert v t)

theorem mem_smallSets (s : ℕ) (p : Finset V) : p ∈ smallSets s ↔ p.card ≤ s := by
  induction s generalizing p with
  | zero =>
    simp [smallSets]
  | succ s ih =>
    constructor
    · intro hp
      obtain ⟨t, ht, hmem⟩ := mem_biUnion.mp hp
      have hts : t.card ≤ s := (ih t).mp ht
      rcases mem_insert.mp hmem with rfl | himg
      · omega
      · obtain ⟨v, _, rfl⟩ := mem_image.mp himg
        exact (card_insert_le v t).trans (Nat.add_le_add_right hts 1)
    · intro hp
      by_cases hle : p.card ≤ s
      · exact mem_biUnion.mpr ⟨p, (ih p).mpr hle, mem_insert_self p _⟩
      · have hpos : 0 < p.card := by omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        let t := p.erase v
        have hts : t.card ≤ s := by
          have hc : t.card = p.card - 1 := card_erase_of_mem hv
          omega
        refine mem_biUnion.mpr ⟨t, (ih t).mpr hts, ?_⟩
        apply mem_insert_of_mem
        exact mem_image.mpr ⟨v, mem_univ v, insert_erase hv⟩

theorem smallSets_card_le (s : ℕ) : (smallSets (V := V) s).card ≤ (Fintype.card V + 1) ^ s := by
  induction s with
  | zero =>
    simp [smallSets]
  | succ s ih =>
    rw [smallSets, pow_succ]
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul (smallSets s)
      (fun t => (insert t (univ.image fun v => insert v t)).card)
      (Fintype.card V + 1) ?_).trans ?_
    · intro t _
      calc
        (insert t (univ.image fun v => insert v t)).card
            ≤ (univ.image fun v => insert v t).card + 1 := card_insert_le _ _
        _ ≤ univ.card + 1 := Nat.add_le_add_right card_image_le 1
        _ = Fintype.card V + 1 := by rw [card_univ]
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right (Fintype.card V + 1) ih

/-- Add a maximum of `s` clean cities to a subset of the dirty set. -/
def portSets (D : Finset V) (s : ℕ) : Finset (Finset V) :=
  D.powerset.biUnion fun a => (smallSets s).image fun b => a ∪ b

theorem mem_portSets (D : Finset V) (s : ℕ) (p : Finset V) :
    p ∈ portSets D s ↔ (p \ D).card ≤ s := by
  constructor
  · intro hp
    obtain ⟨a, ha, himg⟩ := mem_biUnion.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp himg
    have haD := mem_powerset.mp ha
    have hsub : (a ∪ b) \ D ⊆ b := by
      intro x hx
      obtain ⟨hxab, hxD⟩ := mem_sdiff.mp hx
      rcases mem_union.mp hxab with hxa | hxb
      · exact False.elim (hxD (haD hxa))
      · exact hxb
    exact (card_le_card hsub).trans ((mem_smallSets s b).mp hb)
  · intro hp
    let a := p ∩ D
    let b := p \ D
    have ha : a ∈ D.powerset := mem_powerset.mpr inter_subset_right
    have hb : b ∈ smallSets s := (mem_smallSets s b).mpr hp
    apply mem_biUnion.mpr
    refine ⟨a, ha, mem_image.mpr ⟨b, hb, ?_⟩⟩
    ext x
    simp [a, b]
    tauto

theorem portSets_card_le (D : Finset V) (s : ℕ) :
    (portSets D s).card ≤ 2 ^ D.card * (Fintype.card V + 1) ^ s := by
  unfold portSets
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul D.powerset
    (fun a => ((smallSets s).image fun b => a ∪ b).card)
    ((Fintype.card V + 1) ^ s) ?_).trans ?_
  · intro a _
    exact card_image_le.trans (smallSets_card_le s)
  · rw [smul_eq_mul, card_powerset]

/-- The pool contains the two directional port sets. -/
def pools (D : Finset V → Finset V) (s : ℕ) (P : Finset V) : Finset PortPair :=
  portSets (D P) s ×ˢ portSets (D P) s

/-- The executable test limits the clean ports in each direction to `s`. -/
def pass (D : Finset V → Finset V) (s : ℕ) (P : Finset V) (p : PortPair) : Bool :=
  decide ((p.1 \ D P).card ≤ s ∧ (p.2 \ D P).card ≤ s)

theorem pass_eq_true (D : Finset V → Finset V) (s : ℕ) (P : Finset V) (p : PortPair) :
    pass D s P p = true ↔ p ∈ pools D s P := by
  simp [pass, pools, mem_portSets]

omit [Fintype V] in
theorem pass_one_eq (D : Finset V → Finset V) :
    pass D 1 = GlobalPorts.pass D := rfl

/-- Each table obeys the state bound in `k` and `s`. -/
theorem rankRunTable_card (D : Finset V → Finset V) (s k : ℕ)
    (hk : ∀ P, (D P).card ≤ k) (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass D s) t).card ≤
      (2 ^ k * (Fintype.card V + 1) ^ s) ^ 2 * 2 ^ (2 * (k + s)) := by
  refine (TourDecomposition.rankRunTable_card q r (pass D s) (pools D s)
    (pass_eq_true D s) t (k + s) ?_).trans ?_
  · intro p hp
    rw [pools, mem_product, mem_portSets, mem_portSets] at hp
    constructor
    · have hi := (card_le_card (inter_subset_right : p.1 ∩ D t.leaves ⊆ D t.leaves)).trans (hk _)
      have he := card_sdiff_add_card_inter p.1 (D t.leaves)
      omega
    · have hi := (card_le_card (inter_subset_right : p.2 ∩ D t.leaves ⊆ D t.leaves)).trans (hk _)
      have he := card_sdiff_add_card_inter p.2 (D t.leaves)
      omega
  · have hpool : (pools D s t.leaves).card ≤ (2 ^ k * (Fintype.card V + 1) ^ s) ^ 2 := by
      rw [pools, card_product, pow_two]
      exact Nat.mul_le_mul
        ((portSets_card_le _ s).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (hk _))))
        ((portSets_card_le _ s).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (hk _))))
    exact Nat.mul_le_mul_right _ hpool

/-- Write the table bound in powers of `4` and `16`. -/
theorem rankRunTable_card_pow (D : Finset V → Finset V) (s k : ℕ)
    (hk : ∀ P, (D P).card ≤ k) (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass D s) t).card ≤
      4 ^ s * 16 ^ k * (Fintype.card V + 1) ^ (2 * s) := by
  refine (rankRunTable_card D s k hk q r t).trans ?_
  have h1 : 2 ^ (2 * (k + s)) = 4 ^ k * 4 ^ s := by
    calc
      2 ^ (2 * (k + s)) = 2 ^ (2 * k + 2 * s) := by rw [Nat.mul_add]
      _ = 2 ^ (2 * k) * 2 ^ (2 * s) := pow_add 2 (2 * k) (2 * s)
      _ = (2 ^ 2) ^ k * (2 ^ 2) ^ s := by rw [pow_mul, pow_mul]
      _ = 4 ^ k * 4 ^ s := by norm_num
  have h2 : (2 ^ k * (Fintype.card V + 1) ^ s) ^ 2 =
      4 ^ k * (Fintype.card V + 1) ^ (2 * s) := by
    rw [mul_pow]
    have hk4 : (2 ^ k) ^ 2 = 4 ^ k := by
      calc
        (2 ^ k) ^ 2 = 2 ^ (k * 2) := (pow_mul 2 k 2).symm
        _ = 2 ^ (2 * k) := by rw [Nat.mul_comm]
        _ = (2 ^ 2) ^ k := pow_mul 2 2 k
        _ = 4 ^ k := by norm_num
    have hs2 : ((Fintype.card V + 1) ^ s) ^ 2 = (Fintype.card V + 1) ^ (2 * s) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [hk4, hs2]
  have h3 : 4 ^ k * 4 ^ k = 16 ^ k := by
    rw [← mul_pow]
    norm_num
  apply le_of_eq
  rw [h1, h2, ← h3]
  ring

theorem rankRunTable_global_card (D : Finset V) (s : ℕ)
    (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass (fun _ => D) s) t).card ≤
      (2 ^ D.card * (Fintype.card V + 1) ^ s) ^ 2 * 2 ^ (2 * (D.card + s)) :=
  rankRunTable_card (fun _ => D) s D.card (fun _ => le_rfl) q r t

theorem rankRunTable_global_card_of_le (D : Finset V) (s : ℕ) {k : ℕ} (hk : D.card ≤ k)
    (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass (fun _ => D) s) t).card ≤
      (2 ^ k * (Fintype.card V + 1) ^ s) ^ 2 * 2 ^ (2 * (k + s)) :=
  rankRunTable_card (fun _ => D) s k (fun _ => hk) q r t

section OneEndpoint

variable {W : Type*} [DecidableEq W]

/-- Select one endpoint from each exception edge. -/
def oneEndpointCover (pick : W × W → W) (E : Finset (W × W)) : Finset W :=
  E.image pick

/-- Select the first endpoint of each exception edge. -/
def fstCover (E : Finset (W × W)) : Finset W :=
  oneEndpointCover Prod.fst E

theorem oneEndpointCover_card_le (pick : W × W → W) (E : Finset (W × W)) :
    (oneEndpointCover pick E).card ≤ E.card :=
  card_image_le

theorem oneEndpointCover_covers {pick : W × W → W} {E : Finset (W × W)}
    (hpick : ∀ e ∈ E, pick e = e.1 ∨ pick e = e.2) :
    ∀ e ∈ E, e.1 ∈ oneEndpointCover pick E ∨ e.2 ∈ oneEndpointCover pick E := by
  intro e he
  have hmem : pick e ∈ oneEndpointCover pick E := mem_image_of_mem pick he
  rcases hpick e he with h | h
  · exact Or.inl (h ▸ hmem)
  · exact Or.inr (h ▸ hmem)

theorem fstCover_card_le (E : Finset (W × W)) : (fstCover E).card ≤ E.card :=
  oneEndpointCover_card_le Prod.fst E

theorem fstCover_covers (E : Finset (W × W)) :
    ∀ e ∈ E, e.1 ∈ fstCover E ∨ e.2 ∈ fstCover E :=
  oneEndpointCover_covers fun _ _ => Or.inl rfl

end OneEndpoint

private theorem le_of_mul_pred_lt {t m s : ℕ}
    (h1 : t * (t - 1) ≤ m) (h2 : m < s * (s + 1)) : t ≤ s := by
  by_contra hlt
  have hs1 : s + 1 ≤ t := Nat.lt_of_not_ge hlt
  have hs0 : s ≤ t - 1 := Nat.le_sub_one_of_lt hs1
  have hmul : s * (s + 1) ≤ t * (t - 1) := by
    rw [Nat.mul_comm s]
    exact Nat.mul_le_mul hs1 hs0
  omega

omit [Fintype V] in
private theorem image_sdiff_card_le_clean {E C : Finset (V × V)} {f : V × V → V}
    {D : Finset V}
    (hname : ∀ e ∈ E, e.1 ∈ D ∨ e.2 ∈ D → f e ∈ D)
    (hcov : ∀ e ∈ C, e.1 ∈ D ∨ e.2 ∈ D) :
    (E.image f \ D).card ≤ (E.filter fun e => e ∉ C ∧ e.swap ∉ C).card := by
  have hsub : E.image f \ D ⊆ (E.filter fun e => e ∉ C ∧ e.swap ∉ C).image f := by
    intro x hx
    obtain ⟨hximg, hxD⟩ := mem_sdiff.mp hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hximg
    apply mem_image.mpr
    refine ⟨e, mem_filter.mpr ⟨he, ?_, ?_⟩, rfl⟩
    · intro heC
      exact hxD (hname e he (hcov e heC))
    · intro hesC
      have hd : e.1 ∈ D ∨ e.2 ∈ D := (hcov e.swap hesC).symm
      exact hxD (hname e he hd)
  exact (card_le_card hsub).trans card_image_le

/-- A global vertex cover of per-side cross-edge exceptions gives an exact solver. -/
theorem rankSolve_global_edges_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ)
    (C B : Finset V → Finset (V × V)) (D : Finset V) (s : ℕ)
    (hsB : ∀ P ∈ T.sides, 2 * (B P).card < s * (s + 1))
    (hcov : ∀ P ∈ T.sides, ∀ e ∈ C P, e.1 ∈ D ∨ e.2 ∈ D)
    (q : V → V → ℚ) (r : V) (hs : ∀ u v, q u v = q v u)
    (hg : ∀ P ∈ T.sides, ∀ a b x y,
      a ∉ P → x ∉ P → b ∈ P → y ∈ P →
      a ≠ x → b ≠ y →
      (a, b) ∉ C P → (b, a) ∉ C P → (x, y) ∉ C P → (y, x) ∉ C P →
      (a, x) ∉ B P → (x, a) ∉ B P → (b, y) ∉ B P → (y, b) ∉ B P →
      q a x + q b y < q a b + q x y) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (rankSolve q r (pass (fun _ => D) s) T) ∧ ∀ l, IsTour r l →
      pathCost c r (rankSolve q r (pass (fun _ => D) s) T) r ≤ pathCost c r l r := by
  intro c
  obtain ⟨_, l, _, ht, ho, _⟩ := tour_tie_break c (fun _ _ => 0) r
  have hcs : ∀ u v, c u v = c v u := fun u v => by
    change (q u v : ℝ) = (q v u : ℝ)
    exact_mod_cast hs u v
  refine rankSolve_exact q r (pass (fun _ => D) s) (pools (fun _ => D) s)
    (pass_eq_true (fun _ => D) s) T hT hu
    (GlobalPorts.dirtyName D) (GlobalPorts.dirtyName_endpoint D) ht ho ?_
  intro P hP
  have hside : P ∈ T.sides := mem_union_left _ hP
  let cut : V → Bool := fun v => decide (v ∈ P)
  have hgain : ∀ a b x y, cut a = false → cut x = false → cut b = true → cut y = true →
      a ≠ x → b ≠ y →
      (a, b) ∉ C P → (b, a) ∉ C P → (x, y) ∉ C P → (y, x) ∉ C P →
      (a, x) ∉ B P → (x, a) ∉ B P → (b, y) ∉ B P → (y, b) ∉ B P →
      c a x + c b y < c a b + c x y := by
    intro a b x y ha hx hb hy hax hby habC hbaC hxyC hyxC haxB hxaB hbyB hybB
    dsimp only [c]
    exact_mod_cast hg P hside a b x y
      (by simpa [cut] using ha) (by simpa [cut] using hx)
      (by simpa [cut] using hb) (by simpa [cut] using hy)
      hax hby habC hbaC hxyC hyxC haxB hxaB hbyB hybB
  have hcleanIn : (cleanEntries cut (C P) r l).card ≤ s :=
    le_of_mul_pred_lt (clean_entries_sq_le c hcs cut r l ht (C P) (B P) hgain ho) (hsB P hside)
  have hcleanOut : (cleanEntries cutᶜ (C P) r l).card ≤ s :=
    le_of_mul_pred_lt (clean_exits_sq_le c hcs cut r l ht (C P) (B P) hgain ho) (hsB P hside)
  have hforward : ((entries cut r l).image (GlobalPorts.dirtyName D) \ D).card ≤ s :=
    (image_sdiff_card_le_clean (fun e _ hd => GlobalPorts.dirtyName_mem D e hd)
      (hcov P hside)).trans hcleanIn
  have hbackward : ((entries cutᶜ r l).image (GlobalPorts.dirtyName D) \ D).card ≤ s :=
    (image_sdiff_card_le_clean (fun e _ hd => GlobalPorts.dirtyName_mem D e hd)
      (hcov P hside)).trans hcleanOut
  rw [ports_owned (GlobalPorts.dirtyName D) (GlobalPorts.dirtyName_endpoint D) P ht]
  apply (pass_eq_true (fun _ => D) s P _).mpr
  rw [pools, mem_product, mem_portSets, mem_portSets]
  have heq : (fun v => decide (v ∉ P)) = cutᶜ := by
    funext v
    simp [cut]
  rw [heq]
  exact ⟨hforward, hbackward⟩

/-- A global vertex cover of global cross-edge exceptions gives an exact solver. -/
theorem rankSolve_sparse_edges_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ)
    (C B : Finset (V × V)) (D : Finset V) (s : ℕ)
    (hsB : 2 * B.card < s * (s + 1))
    (hcov : ∀ e ∈ C, e.1 ∈ D ∨ e.2 ∈ D)
    (q : V → V → ℚ) (r : V) (hs : ∀ u v, q u v = q v u)
    (hg : ∀ P ∈ T.sides, ∀ a b x y,
      a ∉ P → x ∉ P → b ∈ P → y ∈ P →
      a ≠ x → b ≠ y →
      (a, b) ∉ C → (b, a) ∉ C → (x, y) ∉ C → (y, x) ∉ C →
      (a, x) ∉ B → (x, a) ∉ B → (b, y) ∉ B → (y, b) ∉ B →
      q a x + q b y < q a b + q x y) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (rankSolve q r (pass (fun _ => D) s) T) ∧ ∀ l, IsTour r l →
      pathCost c r (rankSolve q r (pass (fun _ => D) s) T) r ≤ pathCost c r l r :=
  rankSolve_global_edges_exact T hT hu (fun _ => C) (fun _ => B) D s
    (fun _ _ => hsB) (fun _ _ => hcov) q r hs hg

/-- One endpoint for each exceptional cross edge from any side gives an exact solver. -/
theorem rankSolve_oneEndpoint_sides_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ)
    (C B : Finset V → Finset (V × V)) (pick : V × V → V) (s : ℕ)
    (hsB : ∀ P ∈ T.sides, 2 * (B P).card < s * (s + 1))
    (hpick : ∀ e ∈ T.sides.biUnion C, pick e = e.1 ∨ pick e = e.2)
    (q : V → V → ℚ) (r : V) (hs : ∀ u v, q u v = q v u)
    (hg : ∀ P ∈ T.sides, ∀ a b x y,
      a ∉ P → x ∉ P → b ∈ P → y ∈ P →
      a ≠ x → b ≠ y →
      (a, b) ∉ C P → (b, a) ∉ C P → (x, y) ∉ C P → (y, x) ∉ C P →
      (a, x) ∉ B P → (x, a) ∉ B P → (b, y) ∉ B P → (y, b) ∉ B P →
      q a x + q b y < q a b + q x y) :
    let D := oneEndpointCover pick (T.sides.biUnion C)
    let c := fun u v => (q u v : ℝ)
    IsTour r (rankSolve q r (pass (fun _ => D) s) T) ∧ ∀ l, IsTour r l →
      pathCost c r (rankSolve q r (pass (fun _ => D) s) T) r ≤ pathCost c r l r := by
  refine rankSolve_global_edges_exact T hT hu C B
    (oneEndpointCover pick (T.sides.biUnion C)) s hsB ?_ q r hs hg
  intro P hP e he
  exact oneEndpointCover_covers hpick e (mem_biUnion.mpr ⟨P, hP, he⟩)

/-- One endpoint for each global cross-edge exception gives an exact solver. -/
theorem rankSolve_oneEndpoint_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ)
    (C B : Finset (V × V)) (pick : V × V → V) (s : ℕ)
    (hsB : 2 * B.card < s * (s + 1))
    (hpick : ∀ e ∈ C, pick e = e.1 ∨ pick e = e.2)
    (q : V → V → ℚ) (r : V) (hs : ∀ u v, q u v = q v u)
    (hg : ∀ P ∈ T.sides, ∀ a b x y,
      a ∉ P → x ∉ P → b ∈ P → y ∈ P →
      a ≠ x → b ≠ y →
      (a, b) ∉ C → (b, a) ∉ C → (x, y) ∉ C → (y, x) ∉ C →
      (a, x) ∉ B → (x, a) ∉ B → (b, y) ∉ B → (y, b) ∉ B →
      q a x + q b y < q a b + q x y) :
    let D := oneEndpointCover pick C
    let c := fun u v => (q u v : ℝ)
    IsTour r (rankSolve q r (pass (fun _ => D) s) T) ∧ ∀ l, IsTour r l →
      pathCost c r (rankSolve q r (pass (fun _ => D) s) T) r ≤ pathCost c r l r :=
  rankSolve_sparse_edges_exact T hT hu C B (oneEndpointCover pick C) s hsB
    (oneEndpointCover_covers hpick) q r hs hg

/-- The bound on the number of edges limits each table for the one-endpoint cover. -/
theorem rankRunTable_oneEndpoint_card (pick : V × V → V) (C : Finset (V × V)) (s : ℕ)
    (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass (fun _ => oneEndpointCover pick C) s) t).card ≤
      (2 ^ C.card * (Fintype.card V + 1) ^ s) ^ 2 * 2 ^ (2 * (C.card + s)) :=
  rankRunTable_global_card_of_le (oneEndpointCover pick C) s
    (oneEndpointCover_card_le pick C) q r t

/-- The one-endpoint cover gives the XP bound `4^s * 16^|C| * (n+1)^(2*s)`. -/
theorem rankRunTable_oneEndpoint_card_pow (pick : V × V → V) (C : Finset (V × V)) (s : ℕ)
    (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass (fun _ => oneEndpointCover pick C) s) t).card ≤
      4 ^ s * 16 ^ C.card * (Fintype.card V + 1) ^ (2 * s) :=
  rankRunTable_card_pow (fun _ => oneEndpointCover pick C) s C.card
    (fun _ => oneEndpointCover_card_le pick C) q r t

/-- The first-endpoint cover gives an exact solver for sparse dirty edges. -/
theorem rankSolve_fstCover_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ)
    (C B : Finset (V × V)) (s : ℕ)
    (hsB : 2 * B.card < s * (s + 1))
    (q : V → V → ℚ) (r : V) (hs : ∀ u v, q u v = q v u)
    (hg : ∀ P ∈ T.sides, ∀ a b x y,
      a ∉ P → x ∉ P → b ∈ P → y ∈ P →
      a ≠ x → b ≠ y →
      (a, b) ∉ C → (b, a) ∉ C → (x, y) ∉ C → (y, x) ∉ C →
      (a, x) ∉ B → (x, a) ∉ B → (b, y) ∉ B → (y, b) ∉ B →
      q a x + q b y < q a b + q x y) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (rankSolve q r (pass (fun _ => fstCover C) s) T) ∧ ∀ l, IsTour r l →
      pathCost c r (rankSolve q r (pass (fun _ => fstCover C) s) T) r ≤ pathCost c r l r :=
  rankSolve_oneEndpoint_exact T hT hu C B Prod.fst s hsB (fun _ _ => Or.inl rfl) q r hs hg

/-- When `B = ∅` and `s = 1`, the first-endpoint cover gives an exact FPT solver. -/
theorem rankSolve_crossOnly_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ)
    (C : Finset (V × V))
    (q : V → V → ℚ) (r : V) (hs : ∀ u v, q u v = q v u)
    (hg : ∀ P ∈ T.sides, ∀ a b x y,
      a ∉ P → x ∉ P → b ∈ P → y ∈ P →
      a ≠ x → b ≠ y →
      (a, b) ∉ C → (b, a) ∉ C → (x, y) ∉ C → (y, x) ∉ C →
      q a x + q b y < q a b + q x y) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (rankSolve q r (pass (fun _ => fstCover C) 1) T) ∧ ∀ l, IsTour r l →
      pathCost c r (rankSolve q r (pass (fun _ => fstCover C) 1) T) r ≤ pathCost c r l r :=
  rankSolve_fstCover_exact T hT hu C ∅ 1 (by simp) q r hs
    (fun P hP a b x y ha hx hb hy hax hby hab hba hxy hyx _ _ _ _ =>
      hg P hP a b x y ha hx hb hy hax hby hab hba hxy hyx)

/-- When `s = 1`, each table has a maximum of `4 * 16^|C| * (n+1)^2` states. -/
theorem rankRunTable_crossOnly_card (C : Finset (V × V))
    (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass (fun _ => fstCover C) 1) t).card ≤
      4 * 16 ^ C.card * (Fintype.card V + 1) ^ 2 := by
  simpa using rankRunTable_oneEndpoint_card_pow Prod.fst C 1 q r t

#print axioms mem_smallSets
#print axioms smallSets_card_le
#print axioms mem_portSets
#print axioms portSets_card_le
#print axioms pass_eq_true
#print axioms rankRunTable_card
#print axioms rankRunTable_card_pow
#print axioms rankRunTable_global_card
#print axioms oneEndpointCover_card_le
#print axioms oneEndpointCover_covers
#print axioms rankSolve_global_edges_exact
#print axioms rankSolve_sparse_edges_exact
#print axioms rankSolve_oneEndpoint_sides_exact
#print axioms rankSolve_oneEndpoint_exact
#print axioms rankRunTable_oneEndpoint_card
#print axioms rankRunTable_oneEndpoint_card_pow
#print axioms rankSolve_fstCover_exact
#print axioms rankSolve_crossOnly_exact
#print axioms rankRunTable_crossOnly_card

end TourDecomposition.EdgePorts
