import GroupedKey
import DoubleArcs
import StepNext
import StepAllowed
import OrderedCycle

/-!
Packed successor edges remain in the doubled permitted graph.
-/

namespace DoubleOrder

open XorTour XorExpansion Node

noncomputable section

variable {n : ℕ} [NeZero n]

private def base (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)
    (z : Point n) : ℕ :=
  536 * number (groupAt P b x z) + 67 * slot z.1 (block P b x z)

private def rem (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)
    (z : Point n) : ℕ :=
  key P (flip z.1 b) (flip z.1 x) z.2 % 67

omit [NeZero n] in
private theorem packed_eq_base_add_rem
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :
    packed P b x z = base P b x z + rem P b x z := by
  rfl

omit [NeZero n] in
private theorem rem_lt
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :
    rem P b x z < 67 := by
  exact Nat.mod_lt _ (by omega)

omit [NeZero n] in
private theorem base_eq_components
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) {u v : Point n}
    (h : base P b x u = base P b x v) :
    u.1 = v.1 ∧ block P b x u = block P b x v := by
  have hsu := slot_lt u.1 (block P b x u)
  have hsv := slot_lt v.1 (block P b x v)
  have hn : number (group (block P b x u)) = number (group (block P b x v)) := by
    change number (groupAt P b x u) = number (groupAt P b x v)
    unfold base at h
    omega
  have hs : slot u.1 (block P b x u) = slot v.1 (block P b x v) := by
    unfold base at h
    omega
  exact block_injective hn hs

omit [NeZero n] in
private theorem base_eq_of_components
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) {u v : Point n}
    (hc : u.1 = v.1) (hB : block P b x u = block P b x v) :
    base P b x u = base P b x v := by
  rcases u with ⟨cu,u⟩
  rcases v with ⟨cv,v⟩
  dsimp only at hc
  subst cv
  simp only [base,groupAt] at hB ⊢
  rw [hB]

private def first (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)
    (z : Point n) : Point n :=
  (z.1,terminal (block P b x z) (!(direction P (flip z.1 x) (block P b x z))))

private def last (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool)
    (z : Point n) : Point n :=
  (z.1,terminal (block P b x z) (direction P (flip z.1 x) (block P b x z)))

omit [NeZero n] in
private theorem block_first
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :
    block P b x (first P b x z) = block P b x z := by
  simp [first,block,raw]

omit [NeZero n] in
private theorem block_last
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :
    block P b x (last P b x z) = block P b x z := by
  simp [last,block,raw]

omit [NeZero n] in
private theorem key_first
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (B : Block n) :
    key P b x (terminal B (!(direction P x B))) % 67 = 0 := by
  cases hd : direction P x B <;> simp [key,raw,rank,hd]

omit [NeZero n] in
private theorem key_last
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (B : Block n) :
    key P b x (terminal B (direction P x B)) % 67 = 66 := by
  cases hd : direction P x B <;> simp [key,raw,rank,hd]

omit [NeZero n] in
private theorem packed_first
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :
    packed P b x (first P b x z) = base P b x z := by
  rw [packed_eq_base_add_rem]
  have hb := block_first P b x z
  have hbase : base P b x (first P b x z) = base P b x z :=
    base_eq_of_components P b x rfl hb
  rw [hbase]
  change base P b x z +
    key P (flip z.1 b) (flip z.1 x)
      (terminal (block P b x z) (!(direction P (flip z.1 x) (block P b x z)))) % 67 =
      base P b x z
  rw [key_first]
  simp

omit [NeZero n] in
private theorem packed_last
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :
    packed P b x (last P b x z) = base P b x z + 66 := by
  rw [packed_eq_base_add_rem]
  have hb := block_last P b x z
  have hbase : base P b x (last P b x z) = base P b x z :=
    base_eq_of_components P b x rfl hb
  rw [hbase]
  change base P b x z +
    key P (flip z.1 b) (flip z.1 x)
      (terminal (block P b x z) (direction P (flip z.1 x) (block P b x z))) % 67 =
      base P b x z + 66
  rw [key_last]

omit [NeZero n] in
private theorem rem_zero_terminal
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n)
    (h : rem P b x z = 0) : ∃ B t, z.2 = terminal B t := by
  rcases z with ⟨c,z⟩
  cases z with
  | terminal B t => exact ⟨B,t,rfl⟩
  | guardNode B k =>
      cases hd : direction P (flip c x) B <;>
        simp [rem,key,raw,rank,block,hd] at h <;> omega
  | left w =>
      cases hd : direction P (flip c x) w.1 <;>
        simp [rem,key,raw,rank,block,hd] at h <;> omega
  | right w =>
      cases hd : direction P (flip c x) w.1 <;>
        simp [rem,key,raw,rank,block,hd] at h <;> omega
  | clause q =>
      cases hd : direction P (flip c x) (place P (flip c b) (flip c x) q).1 <;>
        simp [rem,key,raw,rank,block,hd] at h <;> omega

omit [NeZero n] in
private theorem rem_last_terminal
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n)
    (h : rem P b x z = 66) : ∃ B t, z.2 = terminal B t := by
  rcases z with ⟨c,z⟩
  cases z with
  | terminal B t => exact ⟨B,t,rfl⟩
  | guardNode B k =>
      cases hd : direction P (flip c x) B <;>
        simp [rem,key,raw,rank,block,hd] at h <;> omega
  | left w =>
      cases hd : direction P (flip c x) w.1 <;>
        simp [rem,key,raw,rank,block,hd] at h <;> omega
  | right w =>
      cases hd : direction P (flip c x) w.1 <;>
        simp [rem,key,raw,rank,block,hd] at h <;> omega
  | clause q =>
      cases hd : direction P (flip c x) (place P (flip c b) (flip c x) q).1 <;>
        simp [rem,key,raw,rank,block,hd] at h <;> omega

omit [NeZero n] in
private theorem base_gap
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) {u v : Point n}
    (h : base P b x u ≠ base P b x v) :
    base P b x u + 67 ≤ base P b x v ∨
      base P b x v + 67 ≤ base P b x u := by
  unfold base at h ⊢
  omega

omit [NeZero n] in
private theorem key_eq_block_rem
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :
    key P (flip z.1 b) (flip z.1 x) z.2 =
      67 * blockNo (block P b x z) + rem P b x z := by
  have hdiv := key_block P b x z
  have hmod := Nat.mod_add_div
    (key P (flip z.1 b) (flip z.1 x) z.2) 67
  unfold rem
  omega

omit [NeZero n] in
private theorem boundary_remainders
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) {u v : Point n}
    (hn : OrderedCycle.next (packed P b x) u v)
    (hbase : base P b x u ≠ base P b x v) :
    rem P b x u = 66 ∧ rem P b x v = 0 := by
  have hu := packed_eq_base_add_rem P b x u
  have hv := packed_eq_base_add_rem P b x v
  have hru := rem_lt P b x u
  have hrv := rem_lt P b x v
  have hgap := base_gap P b x hbase
  constructor
  · by_contra h
    have hru' : rem P b x u < 66 := by omega
    apply hn.2 (last P b x u)
    rw [packed_last]
    unfold OrderedCycle.Between
    omega
  · by_contra h
    have hrv' : 0 < rem P b x v := by omega
    apply hn.2 (first P b x v)
    rw [packed_first]
    unfold OrderedCycle.Between
    omega

omit [NeZero n] in
private theorem local_next_of_same_base
    (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) {u v : Point n}
    (hn : OrderedCycle.next (packed P b x) u v)
    (hbase : base P b x u = base P b x v) :
    OrderedCycle.next (key P (flip u.1 b) (flip u.1 x)) u.2 v.2 := by
  have hcomp := base_eq_components P b x hbase
  have huv : u ≠ v := hn.1
  have hcopy : u.1 = v.1 := hcomp.1
  have hblock : block P b x u = block P b x v := hcomp.2
  have hru := rem_lt P b x u
  have hrv := rem_lt P b x v
  have hpu := packed_eq_base_add_rem P b x u
  have hpv := packed_eq_base_add_rem P b x v
  have hremne : rem P b x u ≠ rem P b x v := by
    intro h
    apply huv
    apply packed_inj P b x
    rw [hpu,hpv,hbase,h]
  have hrem : rem P b x u < rem P b x v := by
    rcases lt_or_gt_of_ne hremne with h|h
    · exact h
    · let w : Point n := (!u.1,u.2)
      have hbw : base P b x u ≠ base P b x w := by
        intro heq
        have hc := (base_eq_components P b x heq).1
        simp [w] at hc
      have hgap := base_gap P b x hbw
      have hpw := packed_eq_base_add_rem P b x w
      have hrw := rem_lt P b x w
      exfalso
      apply hn.2 w
      unfold OrderedCycle.Between
      omega
  refine ⟨?_,?_⟩
  · intro heq
    apply huv
    apply Prod.ext hcopy
    exact heq
  · intro w hw
    have hku := key_eq_block_rem P b x u
    have hkv := key_eq_block_rem P b x v
    have hkv' : key P (flip u.1 b) (flip u.1 x) v.2 =
        67 * blockNo (block P b x u) + rem P b x v := by
      simpa only [hcopy,hblock] using hkv
    have hkq := key_eq_block_rem P b x (u.1,w)
    have hrq := rem_lt P b x (u.1,w)
    have hkeylt : key P (flip u.1 b) (flip u.1 x) u.2 <
        key P (flip u.1 b) (flip u.1 x) v.2 := by omega
    have hbetween :
        key P (flip u.1 b) (flip u.1 x) u.2 <
          key P (flip u.1 b) (flip u.1 x) w ∧
        key P (flip u.1 b) (flip u.1 x) w <
          key P (flip u.1 b) (flip u.1 x) v.2 := by
      unfold OrderedCycle.Between at hw
      omega
    have hblockq : block P b x (u.1,w) = block P b x u := by
      apply blockNo_injective
      have hlo : blockNo (block P b x u) * 67 ≤
          key P (flip u.1 b) (flip u.1 x) w := by omega
      have hhi : key P (flip u.1 b) (flip u.1 x) w <
          (blockNo (block P b x u) + 1) * 67 := by omega
      have hdiv := Nat.div_eq_of_lt_le hlo hhi
      have hkeyBlock := key_block P b x (u.1,w)
      exact hkeyBlock.symm.trans hdiv
    have hrbetween : rem P b x u < rem P b x (u.1,w) ∧
        rem P b x (u.1,w) < rem P b x v := by
      rw [hblockq] at hkq
      have hkq' : key P (flip u.1 b) (flip u.1 x) w =
          67 * blockNo (block P b x u) + rem P b x (u.1,w) := by
        simpa only using hkq
      constructor <;> omega
    have hbaseq : base P b x (u.1,w) = base P b x u :=
      base_eq_of_components P b x rfl hblockq
    apply hn.2 (u.1,w)
    rw [packed_eq_base_add_rem,packed_eq_base_add_rem,packed_eq_base_add_rem,
      hbaseq,hbase]
    unfold OrderedCycle.Between
    omega

omit [NeZero n] in
private theorem parity_flip
    (P : Ports n) (c : Bool) (x : Var n → Bool) (i : Eqn n) :
    parity P (flip c x) i = flip c (parity P x) i := by
  cases c <;> simp [parity,flip,Bool.xor_assoc]

/-- One satisfied equation permits the edge to the next vertex. -/
theorem packed_allowed
    (P : Ports n) (b : Eqn n → Bool) (u : Point n) :
    ∃ i : Eqn n, ∀ x, parity P x i = b i → ∀ v,
      OrderedCycle.next (packed P b x) u v → allowed P b u v := by
  obtain ⟨i,hi⟩ := step_allowed P (flip u.1 b) u.2
  refine ⟨i,fun x hx v hn ↦ ?_⟩
  by_cases hbase : base P b x u = base P b x v
  · have hcomp := base_eq_components P b x hbase
    have hlocal := local_next_of_same_base P b x hn hbase
    have hv := (next_iff P (flip u.1 b) (flip u.1 x) u.2 v.2).mp hlocal
    have hparity : parity P (flip u.1 x) i = flip u.1 b i := by
      rw [parity_flip]
      simp only [flip,hx]
    exact Or.inl ⟨hcomp.1,hv ▸ hi (flip u.1 x) hparity⟩
  · have hr := boundary_remainders P b x hn hbase
    exact Or.inr ⟨hn.1,rem_last_terminal P b x u hr.1,
      rem_zero_terminal P b x v hr.2⟩

#print axioms packed_allowed

end

end DoubleOrder
