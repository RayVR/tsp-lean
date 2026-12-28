import BoundaryPrices.TerminalCuts

/-!
# Three coordinates for the five states of four active ends

Each possible division into two pairs gives a split.
Use a unit vector for a single split. Give the full plane ones on
the two coordinates other than the selected split.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

/-- The set of nonzero coordinates. A plane uses two of the three bits. -/
def bits {K : Type} [Fintype K] [DecidableEq K] (s : K) (P : K → Prop) : Finset K :=
  if ∀ k, P k then univ.erase s else univ.filter P

variable {K : Type} [Fintype K] [DecidableEq K] {P Q : K → Prop}

private theorem bit_count (s : K) (h3 : Fintype.card K = 3) (hall : ∀ k, P k) :
    (bits s P).card = 2 := by
  rw [bits,if_pos hall,card_erase_of_mem (mem_univ s),card_univ,h3]

omit [DecidableEq K] in
private theorem not_single (h3 : Fintype.card K = 3) (hun : ∀ k t, P k → P t → k = t) :
    ¬ ∀ k, P k := by
  intro h
  have hc : (univ : Finset K).card ≤ 1 :=
    card_le_one.mpr (fun a _ b _ => hun a b (h a) (h b))
  rw [card_univ,h3] at hc
  contradiction

/-- No coordinate is common to compatible states. Thus the distance
at a valid join is the sum of the two numbers of nonzero coordinates. -/
theorem compatible_bits (s : K) (h : ∀ k, P k → ¬ Q k) :
    (bits s P ∆ bits s Q).card = (bits s P).card + (bits s Q).card := by
  have sub (B : K → Prop) : ∀ k ∈ bits s B, B k := by
    intro k hk
    rw [bits] at hk
    split at hk
    · exact ‹∀ k, B k› k
    exact (mem_filter.mp hk).2
  have hd : Disjoint (bits s P) (bits s Q) :=
    disjoint_left.mpr fun k hk hq => h k (sub P k hk) (sub Q k hq)
  rw [symmDiff_eq_sup_sdiff_inf,sup_eq_union,inf_eq_inter,disjoint_iff_inter_eq_empty.mp hd,
    sdiff_empty,card_union_of_disjoint hd]

/-- Removal of a unique split deletes one coordinate. -/
theorem single_bit (s : K) (h3 : Fintype.card K = 3) (h : ∃ k, P k)
    (hun : ∀ k t, P k → P t → k = t) (hno : ∀ k, ¬ Q k) :
    (bits s P ∆ bits s Q).card = 1 := by
  obtain ⟨k,hk⟩ := h
  have hq : ¬ ∀ k, Q k := fun H => hno k (H k)
  rw [compatible_bits s (fun i _ => hno i),bits,bits,if_neg (not_single h3 hun),if_neg hq]
  have h1 : univ.filter P = {k} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hi => hun i k hi hk,fun he => he.symm ▸ hk⟩
  have h0 : univ.filter Q = ∅ := by ext i; simp [hno i]
  simp [h0,h1]

variable {z : Row E} {e : E}

omit [Fintype V] in
private theorem survives {T : Finset E} {v : V → Bool} (ht : T ⊆ A) (hp : o ∉ T)
    (hf : Flat g u S (z.edges b) v)
    (hv : ∀ a ∈ A, a ∈ T ↔ v (port g S a) = true)
    (he : v (g e).1 = v (g e).2) : Trace g u S ((z.addEdges {e}).edges b) A o T := by
  refine ⟨ht,hp,v,?_,hv⟩
  intro a ha
  rw [Row.more] at ha
  rcases mem_union.mp ha with ha|ha
  · exact hf a ha
  rw [mem_singleton.mp ha]
  exact fun _ _ _ _ => he

omit [Fintype V] in
/-- If the edge separates two binary labels, their sum stays constant on it. -/
private theorem survivor (h4 : A.card = 4) (ho : o ∈ A)
    (hall : ∀ k : ↥((A.erase o).powersetCard 2), Trace g u S (z.edges b) A o k.val) :
    ∃ k : ↥((A.erase o).powersetCard 2), Trace g u S ((z.addEdges {e}).edges b) A o k.val := by
  have hn : 1 < Fintype.card ↥((A.erase o).powersetCard 2) := by rw [three_splits h4 ho]; decide
  obtain ⟨k,t,hne⟩ := Fintype.one_lt_card_iff_nontrivial.mp hn |>.exists_pair_ne
  obtain ⟨hk,hk',v,hv,hv'⟩ := hall k
  obtain ⟨ht,ht',w,hw,hw'⟩ := hall t
  by_cases hx : v (g e).1 = v (g e).2
  · exact ⟨k,survives hk hk' hv hv' hx⟩
  by_cases hy : w (g e).1 = w (g e).2
  · exact ⟨t,survives ht ht' hw hw' hy⟩
  have truth : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a ^^ c) = (b ^^ d) := by decide
  have hz := truth _ _ _ _ hx hy
  have hd : (A.erase o).card = 3 := by rw [card_erase_of_mem ho,h4]
  have he' := (hall k).xor (hall t)
  have hc := (third_pair hd (hall k).erase_subset (hall t).erase_subset
    (mem_powersetCard.mp k.property).2 (mem_powersetCard.mp t.property).2
    (fun h => hne (Subtype.ext h))).1
  refine ⟨⟨_,mem_powersetCard.mpr ⟨he'.erase_subset,hc⟩⟩,
    survives (v := fun i => v i ^^ w i) he'.1 he'.2.1 ?_ ?_ hz⟩
  · intro a ha h1 h2 h3 h4'
    dsimp only
    rw [hv a ha h1 h2 h3 h4',hw a ha h1 h2 h3 h4']
  intro a ha
  dsimp only
  rw [mem_symmDiff,hv' a ha,hw' a ha]
  cases v (port g S a) <;> cases w (port g S a) <;> decide

omit [Fintype V] in
/-- An edge that removes the selected split changes one bit.
There is no hypothesis on a possible ban of all three splits. -/
theorem exterior_bit (h4 : A.card = 4) (ho : o ∈ A) (s : ↥((A.erase o).powersetCard 2))
    (hs : Trace g u S (z.edges b) A o s.val)
    (hn : ¬ Trace g u S ((z.addEdges {e}).edges b) A o s.val) :
    (bits s (fun k => Trace g u S (z.edges b) A o k.val) ∆
      bits s (fun k => Trace g u S ((z.addEdges {e}).edges b) A o k.val)).card = 1 := by
  let P (k : ↥((A.erase o).powersetCard 2)) := Trace g u S (z.edges b) A o k.val
  let Q (k : ↥((A.erase o).powersetCard 2)) :=
    Trace g u S ((z.addEdges {e}).edges b) A o k.val
  have h3 := three_splits h4 ho
  have uniq (r : Row E)
      (h : ¬ ∀ k : ↥((A.erase o).powersetCard 2), Trace g u S (r.edges b) A o k.val)
      (k t : ↥((A.erase o).powersetCard 2))
      (hk : Trace g u S (r.edges b) A o k.val) (ht : Trace g u S (r.edges b) A o t.val) :
      k = t := by
    by_contra hne
    exact h (fun a => trace_all_pairs ho h4 hk ht (mem_powersetCard.mp k.property).2
      (mem_powersetCard.mp t.property).2 (fun H => hne (Subtype.ext H))
      _ (mem_powersetCard.mp a.property).1 (mem_powersetCard.mp a.property).2)
  by_cases hall : ∀ k, P k
  · have hno : ¬ ∀ k, Q k := fun h => hn (h s)
    obtain ⟨k,hk⟩ := survivor (e := e) h4 ho hall
    have hne : k ≠ s := fun h => hn (h ▸ hk)
    have h1 : bits s Q = {k} := by
      rw [bits,if_neg hno]
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun h => uniq _ hno i k h hk,fun h => h.symm ▸ hk⟩
    have sub : bits s Q ⊆ bits s P := by
      rw [h1,bits,if_pos hall,singleton_subset_iff]
      exact mem_erase.mpr ⟨hne,mem_univ k⟩
    change (bits s P ∆ bits s Q).card = 1
    rw [symmDiff_eq_sup_sdiff_inf,sup_eq_union,inf_eq_inter,union_eq_left.mpr sub,
      inter_eq_right.mpr sub,card_sdiff sub,bit_count s h3 hall,h1,card_singleton]
  refine single_bit (P := P) (Q := Q) s h3 ⟨s,hs⟩ (uniq _ hall) ?_
  intro k hk
  have he := uniq _ hall k s (trace_sub hk) hs
  exact hn (he ▸ hk)

/-- Hamming distance between the split sets before and after one edge. -/
def bitChanges (g : E → V × V) (u : V) (S : Finset V) (b : Bool) (A : Finset E) (o : E)
    (s : ↥((A.erase o).powersetCard 2)) (z : Row E) (e : E) : ℕ :=
  (bits s (fun k => Trace g u S (z.edges b) A o k.val) ∆
    bits s (fun k => Trace g u S ((z.addEdges {e}).edges b) A o k.val)).card

omit [Fintype V] in
theorem no_change (s : ↥((A.erase o).powersetCard 2)) (he : e ∉ inside g S) :
    bitChanges g u S b A o s z e = 0 := by
  have heq : (fun k : ↥((A.erase o).powersetCard 2) => Trace g u S (z.edges b) A o k.val) =
      (fun k => Trace g u S ((z.addEdges {e}).edges b) A o k.val) :=
    funext fun _ => propext ⟨trace_keep he,trace_sub⟩
  unfold bitChanges
  rw [heq]
  simp

/-- The interior has a unique split in each conflict. -/
theorem interior_bit (hu : u ∉ S) (ha : color d.x b ∩ border g S = A)
    (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (s : ↥((A.erase o).powersetCard 2)) {i : X} {k}
    (hk : splitAt g u S b A o f i k) (hn : clears g u S b A o (f i) e) :
    bitChanges g u S b A o s (f i) e = 1 :=
  single_bit (P := splitAt g u S b A o f i) (Q := fun k =>
    Trace g u S (((f i).addEdges {e}).edges b) A o k.val)
    s (three_splits h4 ho) ⟨k,hk⟩ (split_unique hu ha h4 ho hl i) hn

#print axioms compatible_bits
#print axioms single_bit
#print axioms exterior_bit

end
end RailBridge.ShorePrice
