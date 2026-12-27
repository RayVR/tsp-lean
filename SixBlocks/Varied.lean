import SixBlocks.Regular

/-!
# Different blocks at different vertices

Each vertex can have its own cities, internal edges and assignment of ports.
The parity calculation counts each link end in the block that contains it.
Repairs on links stay in the same rows.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E : Type} [Fintype B] [Fintype E] {W F : B → Type}
    [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]
    {a : B × Hub ≃ E × Bool} {d : ∀ i, F i → W i × W i} {t : ∀ i, Hub → W i}

def endpoint (t : ∀ i, Hub → W i) (u : B × Hub) : Sigma W := ⟨u.1,t u.1 u.2⟩

def varied (a : B × Hub ≃ E × Bool) (d : ∀ i, F i → W i × W i) (t : ∀ i, Hub → W i) :
    (Sigma F ⊕ E) → Sigma W × Sigma W
  | .inl ⟨i,e⟩ => (⟨i,(d i e).1⟩, ⟨i,(d i e).2⟩)
  | .inr e => (endpoint t (a.symm (e,false)), endpoint t (a.symm (e,true)))

def assign (x : E → Bool) (y : ∀ i, F i → Bool) : Sigma F ⊕ E → Bool :=
  Sum.elim (fun u => y u.1 u.2) x

omit [∀ i, Fintype (W i)] in
theorem varied_sum {A : Type} [AddCommMonoid A] (a : B × Hub ≃ E × Bool)
    (d : ∀ i, F i → W i × W i) (t : ∀ i, Hub → W i)
    (x : E → Bool) (y : ∀ i, F i → Bool) (b : Bool) (f : Sigma W → A) :
    (∑ u ∈ color (assign x y) b,
      (f (varied a d t u).1 + f (varied a d t u).2)) =
    ∑ i, ((∑ e ∈ color (y i) b, (f ⟨i,(d i e).1⟩ + f ⟨i,(d i e).2⟩)) +
      ∑ w ∈ color (atPorts a x i) b, f ⟨i,t i w⟩) := by
  conv_rhs => rw [sum_add_distrib]
  simp only [color,sum_filter,Fintype.sum_sum_type,Fintype.sum_sigma,assign,varied,
    Sum.elim_inl,Sum.elim_inr]
  congr 1
  have h := ends_sum a (fun v => if x (a v).1 = b then f (endpoint t v) else 0)
  simp only [Equiv.apply_symm_apply] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun e _ => ?_
  by_cases h : x e = b <;> simp [h]

theorem varied_regular [∀ i, DecidableEq (W i)] {r : ℕ} (a : B × Hub ≃ E × Bool)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = r)
    (q : Sigma W → ℕ) :
    (∑ e, (q (varied a d t e).1 + q (varied a d t e).2)) = r * ∑ v, q v := by
  have h := varied_sum a d t (fun _ => true) (fun _ _ => true) true q
  have he : color (assign (fun _ : E => true) (fun i => fun _ : F i => true)) true = univ := by
    ext u
    cases u <;> simp [color,assign]
  rw [he] at h
  rw [h,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hu := evaluation (d i) (t i) (fun _ => true) (fun _ => true) true (fun v => q ⟨i,v⟩)
  simpa only [hr,← mul_sum] using hu.symm

omit [Fintype B] [Fintype E] [∀ i, Fintype (W i)] [∀ i, Fintype (F i)] in
theorem varied_loopless (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hl : ∀ i e, (d i e).1 ≠ (d i e).2) (t : ∀ i, Hub → W i) :
    ∀ e, (varied a d t e).1 ≠ (varied a d t e).2 := by
  rintro (⟨i,e⟩|e)
  · simp [varied,hl]
  exact fun h => baseSix_loopless hd e (congrArg Sigma.fst h)

variable [DecidableEq B] [DecidableEq E] [∀ i, DecidableEq (F i)]

def fixOne {G : Type} [Fintype G] [DecidableEq G] (x : G → Bool) (u : G) (b : Bool) :
    Finset G := univ.filter fun e => u = e ∧ x e ≠ b

theorem color_fixOne {G : Type} [Fintype G] [DecidableEq G] (x : G → Bool) (u : G) (b : Bool) :
    color x b ∪ fixOne x u b = insert u (color x b) := by
  ext e
  by_cases h : x e = b <;> simp [fixOne,color,h]
  exact eq_comm

theorem fixOne_count {J G : Type} [Fintype J] [Fintype G] [DecidableEq G]
    (y : J → G → Bool) {u : J → G} (hu : Function.Injective u) (e : G) :
    copies (fun j : J × Bool => fixOne (y j.1) (u j.1) j.2) e ≤ 1 := by
  rw [copies,← card_filter]
  refine card_le_one.mpr ?_
  rintro ⟨j,b⟩ hj ⟨l,c⟩ hl
  simp only [fixOne,mem_filter,mem_univ,true_and] at hj hl
  have hjl := hu (hj.1.trans hl.1.symm)
  subst l
  exact Prod.ext rfl ((by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ hj.2 hl.2)

def patch (Z : Finset E) (U : ∀ i, Finset (F i)) :
    Finset (Sigma F ⊕ E) := by
  classical
  exact univ.filter (fun e => match e with
    | .inl v => v.2 ∈ U v.1
    | .inr e => e ∈ Z)

omit [∀ i, Fintype (W i)] in
theorem patch_connect {x : E → Bool} {y : ∀ i, F i → Bool} {U : ∀ i, Finset (F i)}
    {b : Bool} {Z : Finset E}
    (hc : Connected (baseSix a) (color x b ∪ Z))
    (hi : ∀ i, Connected (d i) (color (y i) b ∪ U i)) :
    Connected (varied a d t) (color (assign x y) b ∪ patch Z U) := by
  intro f hf
  have h (i : B) (v w : W i) : f ⟨i,v⟩ = f ⟨i,w⟩ := by
    refine hi i (fun q => f ⟨i,q⟩) ?_ v w
    intro e he
    apply hf (.inl ⟨i,e⟩)
    simpa [assign,patch,color] using he
  let r i := t i (false,0)
  have hh (v) (hv : v ∈ color x b ∪ Z) :
      f ⟨(baseSix a v).1,r _⟩ = f ⟨(baseSix a v).2,r _⟩ :=
    (h _ _ _).trans ((hf (.inr v) (by simpa [color,assign,patch] using hv)).trans (h _ _ _))
  rintro ⟨i,v⟩ ⟨j,w⟩
  exact (h i v _).trans ((hc (fun i => f ⟨i,r i⟩) hh i j).trans (h j _ w))

#print axioms varied_sum
#print axioms varied_regular
#print axioms patch_connect

omit [∀ i, Fintype (W i)] in
theorem patch_counts {n : ℕ} {u : ∀ i, Fin n → F i}
    (Z : Fin n × Bool → Finset E) (y : ∀ i, Fin n → F i → Bool)
    (hu : ∀ i, Function.Injective (u i)) :
    let D (j : Fin n × Bool) := patch (Z j) (fun i => fixOne (y i j.1) (u i j.1) j.2)
    (∀ e, copies D (.inr e) = copies Z e) ∧
    (∀ i e, copies D (.inl ⟨i,e⟩) ≤ 1) ∧
    ∀ i e, (∀ j, u i j ≠ e) → copies D (.inl ⟨i,e⟩) = 0 := by
  intro D
  refine ⟨fun _ => by simp [D,copies,patch],?_,fun i e h => by simp [D,copies,patch,fixOne,h]⟩
  intro i e
  simpa [D,copies,patch] using fixOne_count (y i) (hu i) e

#print axioms patch_counts

variable {n : ℕ} {x : Fin n → E → Bool} {Z : Fin n × Bool → Finset E}
    {k m : B → ℕ} {T : ∀ i, Fin (m i) → Fin 3 → F i}

omit [∀ i, Fintype (W i)] in
/-- A repaired quotient need not have connected colors before repair.
Each link keeps its color and its repair count. -/
theorem Repaired.expand (h : Repaired (baseSix a) x Z)
    (hx : ∀ i j, ∃ b, (color (atPorts a (x j) i) b).card = 2)
    (hc : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, n + (P i).card ≤ k i) :
    ∃ p D, Repaired (k := n) (varied a d t) p D ∧
      (∀ j u, p j (.inr u) = x j u) ∧
      (∀ j i v, PathSubtour.Nonconstant (fun s => p j (.inl ⟨i,T i v s⟩))) ∧
      (∀ u, copies D (.inr u) = copies Z u) ∧
      ∀ i u, u ∈ P i → copies D (.inl ⟨i,u⟩) = 0 := by
  choose y e he hP hm hy using fun i =>
    (hc i).assign (P i) (hk i) (fun j => atPorts a (x j) i) (hx i)
  let p j := assign (x j) (fun i => y i j)
  let D (j : Fin n × Bool) := patch (Z j) (fun i => fixOne (y i j.1) (e i j.1) j.2)
  obtain ⟨h₁,h₂,h₃⟩ := patch_counts Z y he
  refine ⟨p,D,⟨?_,fun j => patch_connect (h.connected j)
    (fun i => by rw [color_fixOne]; exact (hy i j.1 j.2).2),?_⟩,
    fun _ _ => rfl,fun j i v => hm i j v,h₁,fun i u hu =>
      h₃ i u (fun j hj => hP i j (hj.symm ▸ hu))⟩
  · intro j b f
    unfold p
    rw [varied_sum]
    exact sum_eq_zero fun i _ => (hy i j b).1 (fun v => f ⟨i,v⟩)
  rintro (⟨i,u⟩|u)
  · exact h₂ i u
  exact (h₁ u).le.trans (h.once _)

omit [∀ i, Fintype (W i)] in
theorem varied_rows [Nontrivial B]
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hc : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, n + (P i).card ≤ k i) :
    ∃ p D, Repaired (k := n) (varied a d t) p D ∧
      (∀ j i v, PathSubtour.Nonconstant (fun s => p j (.inl ⟨i,T i v s⟩))) ∧
      (∀ u, copies D (.inr u) = 0) ∧ ∀ i u, u ∈ P i → copies D (.inl ⟨i,u⟩) = 0 := by
  obtain ⟨q,hq,hx⟩ := link_pair hd h6
  have h : Repaired (k := n) (baseSix a) (fun _ => q) (fun _ => ∅) :=
    ⟨fun _ b => hq b |>.2,fun j => by simpa using (hq j.2).1,fun _ => by simp [copies]⟩
  obtain ⟨p,D,hp,_,hm,hz,hP⟩ := h.expand (fun i _ => hx i) hc P hk
  exact ⟨p,D,hp,hm,fun u => (hz u).trans (by simp [copies]),hP⟩

#print axioms Repaired.expand
#print axioms varied_rows

section
variable {U A X : Type} [Fintype A] [DecidableEq A] {g : A → U × U}
    {p : Fin n → A → Bool} {D : Fin n × Bool → Finset A}

theorem Repaired.project {g' : A → X × X} (h : Repaired g p D)
    (v : U → X) (hv : Function.Surjective v) (hg : ∀ e, g' e = Prod.map v v (g e)) :
    Repaired g' p D := by
  refine ⟨fun j b f => ?_,fun j f hf u w => ?_,h.once⟩
  · simpa only [hg,Prod.map_fst,Prod.map_snd,Function.comp_apply] using h.even j b (f ∘ v)
  obtain ⟨i,rfl⟩ := hv u
  obtain ⟨l,rfl⟩ := hv w
  refine h.connected j (f ∘ v) (fun e he => ?_) i l
  simpa only [hg,Prod.map_fst,Prod.map_snd,Function.comp_apply] using hf e he

end

section
variable {U A : Type} [Fintype A] [DecidableEq A]
    {q : A → U × U} {s : Hub → U} {r l : ℕ} {R : Fin l → Fin 3 → A}

/-- For identical blocks use the product indexing of the cut theorems. -/
theorem Choices.rows [Nontrivial B] (hc : Choices q s r R)
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    ∃ p D, Repaired (k := r) (assembly a q s) p D ∧
      (∀ j i u, PathSubtour.Nonconstant (fun w => p j (.inl (i,R u w)))) ∧
      (∀ e, copies D (.inr e) = 0) := by
  let f := Equiv.sumCongr (Equiv.sigmaEquivProd B A).symm (Equiv.refl E)
  let v := Equiv.sigmaEquivProd B U
  obtain ⟨x,Y,h,hm,hz,_⟩ := varied_rows (W := fun _ => U) (F := fun _ => A)
    (d := fun _ => q) (t := fun _ => s) (k := fun _ => r) (n := r)
    (m := fun _ => l) (T := fun _ => R) hd h6 (fun _ => hc) (fun _ => ∅) (by simp)
  refine ⟨_,_,(h.reindex f).project v v.surjective ?_,fun j i u => hm j i u,fun e => ?_⟩
  · rintro (⟨i,e⟩|e) <;> rfl
  · simpa [copies,f] using hz e

#print axioms Repaired.project
#print axioms Choices.rows

end

end
end RailBridge.SixBlock
