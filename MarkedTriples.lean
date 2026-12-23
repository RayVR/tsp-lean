import MarkedExchange

/-!
# New parity bits at three vertices

Two switches suffice to replace three bits by new bits with the same sum modulo two.
Of six equally likely choices, four give a one at each position.
This count holds for each input.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}

def middleBit : Fin 6 → ZMod 2 := ![0,0,1,1,1,1]

def lastBit (s : ZMod 2) : Fin 6 → ZMod 2 :=
  if s = 0 then ![1,1,0,0,1,1] else ![0,1,0,1,1,1]

def tripleBit (s : ZMod 2) (i : Fin 3) (j : Fin 6) : ZMod 2 :=
  if i = 0 then s + middleBit j + lastBit s j else
  if i = 1 then middleBit j else lastBit s j

theorem triple_count (s : ZMod 2) (i : Fin 3) :
    ∑ j, flag (tripleBit s i j) = 4 := by
  have hs : ∀ s : ZMod 2, ∀ i : Fin 3, (univ.filter (fun j => tripleBit s i j ≠ 0)).card = 4 := by
    decide
  have e (j : Fin 6) : flag (tripleBit s i j) = if tripleBit s i j ≠ 0 then 1 else 0 := by
    simp [flag]
  simp_rw [e, sum_boole, hs]
  norm_num

def markBit (p : V → Fin 4 → E) (x : E → ZMod 2) (i : V) : ZMod 2 := (state (p i) x).1

def tripleMove (p : V → Fin 4 → E) (a b c : V) (y z x : E → ZMod 2) (j : Fin 6) : E → ZMod 2 :=
  let m := markBit p x
  let s := m a + m b + m c
  x + (m b + middleBit j) • y + (m c + lastBit s j) • z

omit [DecidableEq E] in
theorem Legal.smul (t : ZMod 2) {x : E → ZMod 2} (hx : Legal g x) : Legal g (t • x) := by
  intro v
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum,hx v,mul_zero]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem state_smul (t : ZMod 2) (r : Fin 4 → E) (x : E → ZMod 2) :
    state r (t • x) = t • state r x := by
  ext <;> simp [state,mul_add]

variable {a b c : V} {y z : E → ZMod 2}

omit [Fintype E] [DecidableEq E] in
theorem triple_root (hy : Switch p r (Pi.single a 1 + Pi.single b 1) y)
    (hz : Switch p r (Pi.single a 1 + Pi.single c 1) z) (x : E → ZMod 2) (j : Fin 6) :
    state r (tripleMove p a b c y z x j) = state r x := by
  simp [tripleMove,state_add,state_smul,root_zero hy.1,root_zero hz.1]

omit [Fintype E] [DecidableEq E] in
theorem triple_outside (hy : Switch p r (Pi.single a 1 + Pi.single b 1) y)
    (hz : Switch p r (Pi.single a 1 + Pi.single c 1) z)
    {v : V} (h : v ≠ a ∧ v ≠ b ∧ v ≠ c) (x : E → ZMod 2) (j : Fin 6) :
    apart (p v) (tripleMove p a b c y z x j) = apart (p v) x := by
  simp [apart,tripleMove,state_add,state_smul,switch_state hy,switch_state hz,Pi.single_apply,
    h.1,h.2.1,h.2.2]

omit [Fintype E] [DecidableEq E] in
theorem triple_inside (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hy : Switch p r (Pi.single a 1 + Pi.single b 1) y)
    (hz : Switch p r (Pi.single a 1 + Pi.single c 1) z)
    {v : V} (h : v = a ∨ v = b ∨ v = c) (x : E → ZMod 2) :
    ∑ j, apart (p v) (tripleMove p a b c y z x j) = 4 := by
  let s := markBit p x a + markBit p x b + markBit p x c
  rcases h with rfl | rfl | rfl
  · rw [← triple_count s 0]
    refine sum_congr rfl fun j _ => congrArg flag ?_
    simp [s,tripleMove,tripleBit,markBit,state_add,state_smul,switch_state hy,switch_state hz,
      Pi.single_apply,hab,hac]
    abel
  · rw [← triple_count s 1]
    refine sum_congr rfl fun j _ => congrArg flag ?_
    simp [tripleMove,tripleBit,markBit,state_add,state_smul,switch_state hy,switch_state hz,
      Pi.single_apply,Ne.symm hab,hbc,← add_assoc,CharTwo.add_self_eq_zero]
  · rw [← triple_count s 2]
    refine sum_congr rfl fun j _ => congrArg flag ?_
    simp [s,tripleMove,tripleBit,markBit,state_add,state_smul,switch_state hy,switch_state hz,
      Pi.single_apply,Ne.symm hac,Ne.symm hbc,← add_assoc,CharTwo.add_self_eq_zero]

#print axioms triple_inside

end
end RailBridge.Paired

/-!
# Remove dependence on a root event at three vertices

Each vertex keeps its probability of different colors at its marked pair.
At each of the three selected vertices, the new bit is independent of the root event.
The change preserves this independence at the other vertices.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {L : SampleMean E} {s d : BitState} {a b c : V} {y z : E → ZMod 2}

variable {M : SampleMean E}

private theorem triple_some (s v b c : ZMod 2) (h : ¬ (b = 0 ∧ c = 0)) :
    ∃ j : Fin 6, v + middleBit j * b + lastBit s j * c ≠ 0 := by
  revert h c b v s
  decide

omit [DecidableEq E] in
theorem PortSeparation.triple (hl : Samples g L) (hs : PortSeparation g r L)
    (he : ∀ f, ((6 : ℕ) : ℝ) * M f =
      L (fun x => ∑ j, f (tripleMove p a b c y z x j))) :
    PortSeparation g r M := by
  intro e h i
  let f (x : E → ZMod 2) := flag (x e + x (r i))
  let T := tripleMove p a b c y z
  let t := y e + y (r i)
  let u := z e + z (r i)
  let d (x) := markBit p x a + markBit p x b + markBit p x c
  let v (x : E → ZMod 2) := x e + x (r i) + markBit p x b * t + markBit p x c * u
  have calcBit (x j) : f (T x j) = flag (v x + middleBit j * t + lastBit (d x) j * u) := by
    unfold T f v t u d tripleMove
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  by_cases hz : t = 0 ∧ u = 0
  · refine (hs e h i).trans_eq (hl.keep (by decide) he f ?_).symm
    intro x _ j
    rw [calcBit]
    simp [v,hz.1,hz.2,f]
  have hpos : L (fun _ => 1) ≤ L (fun x => ∑ j, f (T x j)) := by
    refine hl.mono fun x _ => ?_
    obtain ⟨k,hk⟩ := triple_some (d x) (v x) t u hz
    calc
      (1:ℝ) = f (T x k) := by rw [calcBit]; simp [flag,hk]
      _ ≤ ∑ j, f (T x j) := single_le_sum
        (f := fun j => f (T x j)) (fun j _ => by simp only [f,flag]; split <;> norm_num) (mem_univ _)
  rw [hl.const,← he] at hpos
  norm_num at hpos
  change 1/6 ≤ M f
  linarith

theorem reset_triple (hp : Orders g p) (hr : Ports g r)
    (hl : Samples g L) (hm : MarkTarget p L) (ht : RootTarget r s L)
    (hsep : PortSeparation g r L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hy : Switch p r (Pi.single a 1 + Pi.single b 1) y)
    (hz : Switch p r (Pi.single a 1 + Pi.single c 1) z) (hd : d ≠ 0) :
    ∃ M : SampleMean E, Samples g M ∧ MarkTarget p M ∧ RootTarget r s M ∧ PortSeparation g r M ∧
      ∀ v, v = a ∨ L (overlap (hold r s d) (p v)) = 1/9 →
        M (overlap (hold r s d) (p v)) = 1/9 := by
  let T := tripleMove p a b c y z
  have hT (x : E → ZMod 2) (hx : Legal g x) (j) : Legal g (T x j) :=
    (hx.add ((hy.legal hp hr).smul _)).add ((hz.legal hp hr).smul _)
  obtain ⟨M,hM,he⟩ := hl.draw (by decide) T hT
  let u := hold r s d
  have hu (x j) : u (T x j) = u x := by simp [u,hold,T,triple_root hy hz]
  refine ⟨M,hM,?_,ht.transfer (hl.keep_state (by decide) he (fun x _ => triple_root hy hz x)),
    hsep.triple hl he,?_⟩
  · intro v
    by_cases hv : v = a ∨ v = b ∨ v = c
    · have h := he (apart (p v))
      have hf : (fun x => ∑ j, apart (p v) (T x j)) = (fun _ => 4) :=
        funext (triple_inside hab hac hbc hy hz hv)
      rw [hf, hl.const] at h
      norm_num at h
      linarith
    push_neg at hv
    exact (hl.keep (by decide) he _ (fun x _ => triple_outside hy hz hv x)).trans (hm v)
  intro v hv
  by_cases hb : v = a ∨ v = b ∨ v = c
  · have hf : (fun x => ∑ j, overlap u (p v) (T x j)) = (2:ℝ) • massOf u := by
      funext x
      have hs : ∑ j, apart (p v) (T x j) = 4 := triple_inside hab hac hbc hy hz hb x
      simp only [overlap,hu,Pi.smul_apply,smul_eq_mul,massOf]
      cases hu' : u x <;> norm_num [sum_sub_distrib,hs]
    have h := he (overlap u (p v))
    rw [hf, map_smul,smul_eq_mul,ht.held hd] at h
    norm_num at h
    change M (overlap u (p v)) = 1/9
    linarith
  push_neg at hb
  refine (hl.keep (by decide) he (overlap u (p v)) ?_).trans (hv.resolve_left hb.1)
  intro x _ j
  simp only [overlap, hu, show apart (p v) (T x j) = apart (p v) x from
    triple_outside hy hz hb x j]

variable [Fintype V]

/-- The triples can overlap. Only the number of locked vertices matters. -/
theorem reset_locked (hp : Orders g p) (hr : Ports g r)
    (hl : Samples g L) (hm : MarkTarget p L) (ht : RootTarget r s L)
    (hsep : PortSeparation g r L) (hs : ∀ i, Locked p r i → ¬ ∃ y, Switch p r (Pi.single i 1) y)
    (D : Finset V) (hD : ∀ i, i ∈ D ↔ Locked p r i)
    (h3 : 3 ≤ D.card) (hd : d ≠ 0) :
    ∃ M : SampleMean E, Samples g M ∧ MarkTarget p M ∧ RootTarget r s M ∧ PortSeparation g r M ∧
      ∀ v, v ∈ D → M (overlap (hold r s d) (p v)) = 1/9 := by
  suffices ∀ T : Finset V, T ⊆ D → ∃ M : SampleMean E,
      Samples g M ∧ MarkTarget p M ∧ RootTarget r s M ∧ PortSeparation g r M ∧
      ∀ v, v ∈ T → M (overlap (hold r s d) (p v)) = 1/9 from this D (Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨L,hl,hm,ht,hsep,fun _ h => by simp at h⟩
  | @insert a T _ ih =>
    intro h
    have ha := (hD a).mp (h (mem_insert_self _ _))
    obtain ⟨M,hM,hpM,hrM,hsM,htM⟩ := ih ((subset_insert _ _).trans h)
    have h2 : 1 < (D.erase a).card := by rw [card_erase_of_mem ((hD a).mpr ha)]; omega
    obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp h2
    obtain ⟨hba,hb'⟩ := mem_erase.mp hb
    obtain ⟨hca,hc'⟩ := mem_erase.mp hc
    have hbL := (hD b).mp hb'
    have hcL := (hD c).mp hc'
    obtain ⟨y,hy⟩ := switch_two hp hr ha hbL (hs _ ha) (hs _ hbL)
    obtain ⟨z,hz⟩ := switch_two hp hr ha hcL (hs _ ha) (hs _ hcL)
    obtain ⟨N,hN,hpN,hrN,hsN,hbN⟩ :=
      reset_triple hp hr hM hpM hrM hsM hba.symm hca.symm hbc hy hz hd
    exact ⟨N,hN,hpN,hrN,hsN,fun v hv => hbN v ((mem_insert.mp hv).imp_right (htM v))⟩

#print axioms reset_locked

end
end RailBridge.Paired

/-!
# A bound on monochrome vertices in a marked distribution

Each change of a mark increases the set of switches with zero root labels
that preserve all marked parities.
At a terminal choice, each locked vertex sees the same nonconstant root split.
One correction suffices for three or more such vertices.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {L : SampleMean E} {s d : BitState}

theorem FixedPairs.root_ne {z : E → ZMod 2} (hp : Orders g p) (hr : Ports g r)
    (hz : FixedPairs p z) (hn : ¬ ∀ j, z (r j) = z (r 0)) : state r z ≠ 0 := by
  intro he
  have h1 : z (r 0) = z (r 1) := by
    have hh : z (r 0) + z (r 1) = 0 := congrArg Prod.fst he
    rwa [← CharTwo.sub_eq_add,sub_eq_zero] at hh
  have h2 : z (r 0) = z (r 2) := by
    have hh : z (r 0) + z (r 2) = 0 := congrArg Prod.snd he
    rwa [← CharTwo.sub_eq_add,sub_eq_zero] at hh
  have h3 := hz.root_sum hp hr
  rw [Fin.sum_univ_four, ← h1, ← h2, CharTwo.add_self_eq_zero, zero_add,
    ← CharTwo.sub_eq_add, sub_eq_zero] at h3
  exact hn (fun j => by fin_cases j <;> first | rfl | exact h1.symm | exact h2.symm | exact h3.symm)

theorem terminal_law (hp : Orders g p) (hr : Ports g r)
    (hl : Samples g L) (hm : MarkTarget p L) (ht : RootTarget r s L)
    (hsep : PortSeparation g r L) (hs : ∀ i, Locked p r i → ¬ ∃ y, Switch p r (Pi.single i 1) y) :
    LocalLaw g p r s := by
  classical
  let D := univ.filter (Locked p r)
  have hD (v) : v ∈ D ↔ Locked p r v := by simp [D]
  by_cases he : D.Nonempty
  case neg =>
    refine free_vertices hp hr hl hm ht hsep ∅ (by simp) (fun v hv => ?_)
    exact (he ⟨v,(hD v).mpr hv⟩).elim
  obtain ⟨v,hv⟩ := he
  have hv' := (hD v).mp hv
  obtain ⟨y,hy,hyv⟩ := fixed_gap_of_no_switch hp hr (hs v hv')
  have hn : ¬ ∀ j, y (r j) = y (r 0) :=
    fun hh => zero_ne_one ((hv'.zero_of_const hy hh).symm.trans hyv)
  let d := state r y
  have hd : d ≠ 0 := hy.root_ne hp hr hn
  let u := hold r s d
  obtain ⟨M,hM,hpM,hrM,hspM,hjoint⟩ : ∃ M : SampleMean E, Samples g M ∧ MarkTarget p M ∧
      RootTarget r s M ∧ PortSeparation g r M ∧
      (3 ≤ D.card → ∀ i ∈ D, M (overlap u (p i)) = 1/9) := by
    by_cases h3 : 3 ≤ D.card
    · obtain ⟨M,h1,h2,h3',hsep',h4⟩ := reset_locked hp hr hl hm ht hsep hs D hD h3 hd
      exact ⟨M,h1,h2,h3',hsep',fun _ => h4⟩
    exact ⟨L,hl,hm,ht,hsep,fun h => (h3 h).elim⟩
  obtain ⟨N,hN,hh⟩ := hM.draw (k := 2) (by decide) (exchange u y) (fun x hx j => by
    unfold exchange
    split
    · exact hx
    · exact hx.add (hy.legal hp hr))
  let A := if 3 ≤ D.card then (∅ : Finset V) else D
  have hA : A.card ≤ 2 := by unfold A; split; simp; omega
  refine free_vertices hp hr hN (exchange_marks hM hh hy hpM)
    (hrM.exchange hM hh) (hspM.exchange hM hh (hrM.held hd).le) A hA (fun i hi => ?_)
  have hi' : state (p i) y = (0,1) := by
    rw [fixed_state hy,hi.gap_one hp hr (hs i hi) hy hn]
  have hu : M (massOf u) = 1/3 := hrM.held hd
  refine exchange_bound hM hh (hpM i) hi' hu.le ?_
  by_cases h3 : 3 ≤ D.card
  · rw [hjoint h3 i ((hD i).mpr hi)]
    split <;> norm_num
  have hsmall : M (overlap u (p i)) ≤ M (massOf u) := by
    refine hM.mono fun x _ => ?_
    unfold overlap massOf apart flag
    split_ifs <;> norm_num
  have hmem : i ∈ A := by simpa [A,h3] using (hD i).mpr hi
  rw [if_pos hmem]
  linarith

/-- Only the marked parity and the root probabilities are necessary as initial data.
The changes of the marks preserve the graph and the input root law. -/
theorem local_law (hr : Ports g r)
    (hb : ∀ q, Orders g q → ∃ M : SampleMean E,
      Samples g M ∧ MarkTarget q M ∧ RootTarget r s M ∧ PortSeparation g r M)
    {p : V → Fin 4 → E} (hp : Orders g p) : LocalLaw g p r s := by
  by_cases h : ∀ i, Locked p r i → ¬ ∃ y, Switch p r (Pi.single i 1) y
  · obtain ⟨L,hl,hm,ht,hsep⟩ := hb p hp
    exact terminal_law hp hr hl hm ht hsep h
  push_neg at h
  obtain ⟨i,hi,y,hy⟩ := h
  exact LocalLaw.restore hp hr hy (local_law hr hb (hp.remark_at i _))
termination_by Set.ncard {z | ¬ Quiet p r z}
decreasing_by
  have hsub := quiet_more hi hy
  apply Set.ncard_lt_ncard
  exact ⟨fun z hz hz' => hz (hsub.1 hz'), fun h => hsub.2 fun z hz =>
    Classical.byContradiction fun hn => h hn hz⟩
  exact Set.toFinite _

#print axioms local_law

end
end RailBridge.Paired
