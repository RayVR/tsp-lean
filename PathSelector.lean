import PathShortcut
import TerminalJoin

/-!
# Parity joins that select one city in each block

Give each block a terminal. An odd degree with mean one must equal one.
The incident city identifies the selected end.
-/

namespace PathMinimum

open Finset FractionalCuts

noncomputable section

variable {V B : Type}

section
variable [Fintype V] [DecidableEq V]

/-- A positive row of a parity join uses only edges of positive weight. -/
theorem supported_joins (S : Finset V) (z : V → V → ℝ)
    (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0) (hn : ∀ i j, 0 ≤ z i j)
    (hcut : ∀ U : Finset V, Odd (U ∩ S).card → 2 ≤ cutWeight z U) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (J : I → List (V × V)),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ (∀ i, ∀ e ∈ J i, z e.1 e.2 ≠ 0) ∧
      (∀ i, ∀ f : V → ZMod 2, edgeSum (fun a b => f a + f b) (J i) = ∑ v ∈ S, f v) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        ∑ i, p i * edgeSum c (J i) = objective c z / 2 := by
  classical
  obtain ⟨I,hI,p,E,hE,d,hp,h1,hl,ho,hc⟩ := terminal_join S z hs hd hn hcut
  let P := univ.filter fun i => 0 < p i
  have hP (i : P) := (mem_filter.mp i.property).2
  have hsum (f : I → ℝ) : ∑ i : P, p i * f i = ∑ i, p i * f i := by
    rw [sum_coe_sort P (fun i => p i * f i)]
    refine sum_subset (subset_univ _) fun i hi h => ?_
    have he : p i = 0 := le_antisymm (not_lt.mp fun h' => h (mem_filter.mpr ⟨hi,h'⟩)) (hp i)
    rw [he,zero_mul]
  let J (i : I) := univ.toList.map (d i)
  have hJ {A : Type} [AddCommMonoid A] (f : V → V → A) (i : I) :
      edgeSum f (J i) = ∑ e, f (d i e).1 (d i e).2 := by
    simp [edgeSum,J,List.map_map,Function.comp_def]
  refine ⟨P,inferInstance,fun i => p i,fun i => J i,hP,by
    simpa [h1] using hsum (fun _ => 1),?_,fun i f => (hJ _ _).trans (ho i f),?_⟩
  · let c (a b : V) : ℝ := if z a b = 0 ∧ a ≠ b then 1 else 0
    have hc0 : objective c z = 0 := by
      have he (a b) : c a b * z a b = 0 := by
        unfold c
        split
        · rename_i h
          rw [h.1,mul_zero]
        simp
      simp [objective,he]
    have hz := hc c (fun a b => by simp only [c,hs a b,ne_comm (a := a)]) (fun a => by simp [c])
    rw [hc0,zero_div] at hz
    have hp' (a b) : 0 ≤ c a b := by unfold c; split <;> norm_num
    intro i e he h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    have hz' := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hp j) (sum_nonneg fun _ _ => hp' _ _))).mp hz i (mem_univ _)
    have h0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => hp' _ _)).mp
      ((mul_eq_zero.mp hz').resolve_left (hP i).ne') k (mem_univ _)
    simp [c,h,hl] at h0
  · intro c cs cd
    rw [hsum (fun i => edgeSum c (J i))]
    simp_rw [hJ]
    exact hc c cs cd

end

variable [DecidableEq B]

/-- Original edges have weight z. New terminals have total incident weight two
when each block has total selection probability one. -/
def withTerminals (b : V → B) (a : V → ℝ) (z : V → V → ℝ) :
    V ⊕ B → V ⊕ B → ℝ
  | .inl v, .inl w => z v w
  | .inl v, .inr i | .inr i, .inl v => if b v = i then 2 * a v else 0
  | .inr _, .inr _ => 0

theorem withTerminals_symm {z : V → V → ℝ} (hs : ∀ v w, z v w = z w v)
    (b : V → B) (a : V → ℝ) :
    ∀ i j, withTerminals b a z i j = withTerminals b a z j i := by
  rintro (v|i) (w|j) <;> simp [withTerminals,hs]

variable {b : V → B} {a : V → ℝ} {z : V → V → ℝ}

private theorem split_edges (J : List ((V ⊕ B) × (V ⊕ B)))
    (hs : ∀ e ∈ J, withTerminals b a z e.1 e.2 ≠ 0) :
    ∃ (L : List (V × V)) (T : List V),
      ∀ {A : Type} [AddCommMonoid A] (c : V ⊕ B → V ⊕ B → A), (∀ i j, c i j = c j i) →
        edgeSum c J = edgeSum (fun v w => c (.inl v) (.inl w)) L +
          (T.map fun v => c (.inl v) (.inr (b v))).sum := by
  induction J with
  | nil => exact ⟨[],[],fun _ _ => by simp⟩
  | cons e J ih =>
    obtain ⟨L,T,he⟩ := ih fun u hu => hs u (List.mem_cons_of_mem _ hu)
    have h := hs e List.mem_cons_self
    rcases e with ⟨v|i,w|j⟩
    · exact ⟨(v,w)::L,T,fun c hc => by rw [edgeSum_cons,he c hc,edgeSum_cons,add_assoc]⟩
    · have hj : b v = j := by by_contra hh; simp [withTerminals,hh] at h
      subst j
      exact ⟨L,v :: T,fun c hc => by rw [edgeSum_cons,he c hc,List.map_cons,List.sum_cons,add_left_comm]⟩
    · have hi : b w = i := by by_contra hh; simp [withTerminals,hh] at h
      subst i
      exact ⟨L,w :: T,fun c hc => by
        rw [edgeSum_cons,he c hc,List.map_cons,List.sum_cons,hc (.inr (b w)) (.inl w),add_left_comm]⟩
    · exact False.elim (h rfl)

variable [Fintype V] [Fintype B]

/-- An edge from a terminal to its block has one prescribed price. -/
theorem withTerminals_value (b : V → B) (a : V → ℝ) (z : V → V → ℝ)
    (c : V ⊕ B → V ⊕ B → ℝ) (hs : ∀ i j, c i j = c j i) :
    objective c (withTerminals b a z) =
      objective (fun v w => c (.inl v) (.inl w)) z +
        2 * ∑ v, a v * c (.inl v) (.inr (b v)) := by
  have he (v : V) (j : B) : c (.inr j) (.inl v) = c (.inl v) (.inr j) := hs _ _
  simp only [objective,Fintype.sum_sum_type,withTerminals,he,mul_zero,sum_const_zero,
    add_zero,sum_add_distrib]
  rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset V))]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  have h (v) : c (.inl v) (.inr (b v)) * (2 * a v) = 2 * (a v * c (.inl v) (.inr (b v))) := by ring
  simp_rw [h,← mul_sum]
  ring

variable [DecidableEq V]

def terminals : Finset (V ⊕ B) := univ.image Sum.inr

private def siteCost (c : V → V → ℝ) (f : V → ℝ) : V ⊕ B → V ⊕ B → ℝ
  | .inl v, .inl w => c v w
  | .inl v, .inr _ | .inr _, .inl v => f v
  | .inr _, .inr _ => 0

private theorem join_rows (b : V → B) (ha : ∀ v, 0 ≤ a v)
    (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0) (hn : ∀ i j, 0 ≤ z i j)
    (hcut : ∀ U, Odd (U ∩ terminals).card → 2 ≤ cutWeight (withTerminals b a z) U) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (L : I → List (V × V)) (T : I → List V),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, ∀ f : B → ZMod 2, ((T i).map (f ∘ b)).sum = ∑ j, f j) ∧
      (∀ i, ∀ f : V → ZMod 2, edgeSum (fun u v => f u + f v) (L i) = ((T i).map f).sum) ∧
      (∀ f : V → ℝ, (∑ i, p i * ((T i).map f).sum) = ∑ v, a v * f v) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        ∑ i, p i * edgeSum c (L i) = objective c z / 2 := by
  classical
  have hdiag : ∀ v, withTerminals b a z v v = 0 := by rintro (v|i) <;> simp [withTerminals,hd]
  have hnn : ∀ i j, 0 ≤ withTerminals b a z i j := by
    rintro (u|i) (v|j) <;> simp [withTerminals,hn,ite_nonneg,ha]
  obtain ⟨I,hI,p,J,hp,hp1,hJ,ho,hc⟩ := supported_joins terminals _ (withTerminals_symm hs b a)
    hdiag hnn hcut
  choose L T he using fun i => split_edges (J i) (hJ i)
  have parity (i : I) (f : V → ZMod 2) (g : B → ZMod 2) :
      edgeSum (fun u v => f u + f v) (L i) + ((T i).map fun v => f v + g (b v)).sum =
        ∑ j, g j := by
    have h := ho i (Sum.elim f g)
    rw [he i _ (fun u v => add_comm _ _),terminals,sum_image (fun _ _ _ _ => Sum.inr.inj)] at h
    exact h
  have value (c : V → V → ℝ) (cs : ∀ i j, c i j = c j i) (cd : ∀ i, c i i = 0)
      (f : V → ℝ) :
      (∑ i, p i * (edgeSum c (L i) + ((T i).map f).sum)) =
        (objective c z + 2 * ∑ v, a v * f v) / 2 := by
    have hsym : ∀ i j, siteCost (B := B) c f i j = siteCost c f j i := by
      rintro (u|i) (v|j) <;> simp [siteCost,cs]
    have h := hc _ hsym (by rintro (u|i) <;> simp [siteCost,cd])
    rw [withTerminals_value _ _ _ _ hsym] at h
    simp_rw [fun i => he i _ hsym] at h
    exact h
  refine ⟨I,hI,p,L,T,hp,hp1,?_,?_,?_,?_⟩
  · intro i g
    simpa [edgeSum,Function.comp_def] using parity i (fun _ => 0) g
  · intro i f
    have h := parity i f (fun _ => 0)
    simp only [add_zero,sum_const_zero] at h
    exact add_right_cancel (h.trans ((show ∀ x : ZMod 2, x + x = 0 by decide) _).symm)
  · intro f
    have h := value (fun _ _ => 0) (fun _ _ => rfl) (fun _ => rfl) f
    simpa [edgeSum,objective] using h
  · intro c cs cd
    simpa using value c cs cd (fun _ => 0)

omit [Fintype V] in
theorem flag_count {A : Type} [AddCommMonoidWithOne A] (v : V) (T : List V) :
    (T.map fun w => if w = v then (1 : A) else 0).sum = ↑(T.count v) := by
  induction T with
  | nil => simp
  | cons w T ih =>
    by_cases h : w = v <;> simp [List.count_cons,ih,h,add_comm]

omit [Fintype V] in
private theorem flag_parity (v : V) (L : List (V × V)) :
    edgeSum (fun u w => (if u = v then 1 else 0 : ZMod 2) + (if w = v then 1 else 0)) L =
      ↑(edgeSum (hits v) L) := by
  induction L with
  | nil => simp
  | cons e _ ih => obtain ⟨u,w⟩ := e; simp [ih,hits]

private theorem one_of_mean {I : Type} [Fintype I] {p : I → ℝ} {k : I → ℕ}
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hk : ∀ i, (k i : ZMod 2) = 1)
    (he : ∑ i, p i * k i = 1) (i : I) : k i = 1 := by
  have hlo (j : I) : 1 ≤ k j := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have h' := hk j
    simp [h] at h')
  by_contra! h
  have hlt := sum_lt_sum (s := univ)
    (fun j _ => mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ k j by exact_mod_cast hlo j) (hp j).le)
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (by exact_mod_cast (lt_of_le_of_ne (hlo i) (Ne.symm h)))
      (hp i)⟩
  simp [he,h1] at hlt

/-- Pair the blocks by a matching on the cities. Each block supplies one end.
The prescribed selection probability at v is a v. The law works for all metrics. -/
theorem selector_law (b : V → B) (ha : ∀ v, 0 ≤ a v)
    (hunit : ∀ j, (∑ v, if b v = j then a v else 0) = 1)
    (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0) (hn : ∀ i j, 0 ≤ z i j)
    (hcut : ∀ U, Odd (U ∩ terminals).card → 2 ≤ cutWeight (withTerminals b a z) U) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (M : I → List (V × V)) (T : I → List V),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i j, ((T i).map b).count j = 1) ∧
      (∀ i v, edgeSum (hits v) (M i) = (T i).count v) ∧
      (∀ v, (∑ i, p i * ((T i).count v : ℝ)) = a v) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        ∑ i, p i * edgeSum c (M i) ≤ objective c z / 2 := by
  obtain ⟨I,hI,p,L,T,hp,h1,hb,hv,he,hc⟩ := join_rows b ha hs hd hn hcut
  have hcount (i : I) (j : B) : ((T i).map b).count j = 1 := by
    have ho (k : I) : (↑(((T k).map b).count j) : ZMod 2) = 1 := by
      rw [← flag_count,List.map_map,hb]
      simp
    refine one_of_mean hp h1 ho ?_ i
    simp_rw [← flag_count (A := ℝ), List.map_map, he]
    simpa [Function.comp_def] using hunit j
  have hnd (i : I) : (T i).Nodup :=
    List.Nodup.of_map b (List.nodup_iff_count_le_one.mpr (fun j => (hcount i j).le))
  choose M hl hpar hle using fun i => shortcut_join (L i)
  refine ⟨I,hI,p,M,T,hp,h1,hcount,?_,?_,?_⟩
  · intro i v
    have h := hv i (fun w => if w = v then 1 else 0)
    rw [flag_parity,flag_count,← hpar] at h
    have h₁ := hl i v
    have h₂ := List.nodup_iff_count_le_one.mp (hnd i) v
    interval_cases edgeSum (hits v) (M i) <;> interval_cases (T i).count v <;> simp_all
  · intro v
    simp_rw [← flag_count (A := ℝ),he]
    simp
  · intro c cs cd ct
    rw [← hc c cs cd]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i c cs cd ct) (hp i).le

#print axioms supported_joins
#print axioms withTerminals_value
#print axioms selector_law

end
end PathMinimum
