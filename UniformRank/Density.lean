import GraphTrace
import RankSplice
import ThreeConnections

/-! A minimal dense set admits a packing of connections at the required density. -/

namespace RailBridge.Paired

open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def inside (a : E → V × V) (U : Finset V) : Finset E :=
  univ.filter fun e ↦ (a e).1 ≠ (a e).2 ∧ (a e).1 ∈ U ∧ (a e).2 ∈ U

omit [Fintype V] [DecidableEq E] in
@[local simp] private theorem mem_inside {a : E → V × V} {U : Finset V} {e : E} :
    e ∈ inside a U ↔ (a e).1 ≠ (a e).2 ∧ (a e).1 ∈ U ∧ (a e).2 ∈ U := by
  simp [inside]

omit [Fintype V] in
private theorem dense_piece {a : E → V × V} {k b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (hex : ∃ U : Finset V,
      2 ≤ U.card ∧ k * (U.card - 1) ≤ b * (inside a U).card) :
    ∃ U : Finset V, 2 ≤ U.card ∧
      ∃ g : ↥(inside a U) → ↥U × ↥U,
        (∀ e, ((g e).1.val, (g e).2.val) = a e.val) ∧
        Connected g univ ∧
        ∃ F : Fin k → Finset ↥(inside a U),
          (∀ j, Connected g (F j)) ∧
          ∀ e, (univ.filter fun j ↦ e ∈ F j).card ≤ b := by
  classical
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  let P (n : ℕ) := ∃ U : Finset V, U.card = n ∧ 2 ≤ U.card ∧
    k * (U.card - 1) ≤ b * (inside a U).card
  have hP : ∃ n, P n := by
    obtain ⟨U, hU, hd⟩ := hex
    exact ⟨U.card, U, rfl, hU, hd⟩
  let n := Nat.find hP
  obtain ⟨U, hUn, hU, hdense⟩ := Nat.find_spec hP
  have hminimal (T : Finset V) (hT : 2 ≤ T.card)
      (hd : k * (T.card - 1) ≤ b * (inside a T).card) : U.card ≤ T.card := by
    have hm := Nat.find_min' hP ⟨T, rfl, hT, hd⟩
    simpa [n, hUn] using hm
  let g : ↥(inside a U) → ↥U × ↥U := fun e ↦
    (⟨(a e.val).1, (mem_inside.mp e.property).2.1⟩,
      ⟨(a e.val).2, (mem_inside.mp e.property).2.2⟩)
  have hedge (e : ↥(inside a U)) : ((g e).1.val, (g e).2.val) = a e.val := rfl
  have hdensity (l : ↥U → ↥U) :
      k * ((univ.image l).card - 1) ≤
        b * (univ.filter fun e => l (g e).1 ≠ l (g e).2).card := by
    let B := univ.image l
    let W (q : ↥U) := univ.filter fun v : ↥U ↦ l v = q
    let T (q : ↥U) := (W q).image Subtype.val
    let N := univ.filter fun e : ↥(inside a U) ↦ l (g e).1 = l (g e).2
    let C := univ.filter fun e : ↥(inside a U) ↦ l (g e).1 ≠ l (g e).2
    by_cases hB : B.card ≤ 1
    · have hz : B.card - 1 = 0 := Nat.sub_eq_zero_of_le hB
      change k * (B.card - 1) ≤ b * C.card
      simp [hz]
    have hBone : 1 < B.card := lt_of_not_ge hB
    have hWpos (q : ↥U) (hq : q ∈ B) : 0 < (W q).card := by
      obtain ⟨v, _, hv⟩ := mem_image.mp hq
      exact card_pos.mpr ⟨v, by simp [W, hv]⟩
    have hWcard (q : ↥U) : (T q).card = (W q).card := by
      exact card_image_of_injective _ Subtype.val_injective
    have hWsum : ∑ q ∈ B, (W q).card = U.card := by
      have h := card_eq_sum_card_fiberwise (s := (univ : Finset ↥U)) (t := B)
        (f := l) (fun v _ ↦ mem_image_of_mem l (mem_univ v))
      simpa [B, W] using h.symm
    have hranksum : ∑ q ∈ B, ((W q).card - 1) = U.card - B.card := by
      have hadd : (∑ q ∈ B, ((W q).card - 1)) + B.card = U.card := by
        calc
          _ = (∑ q ∈ B, ((W q).card - 1)) + ∑ _q ∈ B, 1 := by simp
          _ = ∑ q ∈ B, ((W q).card - 1 + 1) := by rw [sum_add_distrib]
          _ = ∑ q ∈ B, (W q).card := by
            apply sum_congr rfl
            intro q hq
            have := hWpos q hq
            omega
          _ = U.card := hWsum
      omega
    have hTsub (q : ↥U) : T q ⊆ U := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := mem_image.mp hv
      exact w.property
    have hTproper (q : ↥U) (hq : q ∈ B) : (T q).card < U.card := by
      apply lt_of_le_of_ne (card_le_card (hTsub q))
      intro heq
      have hTU : T q = U := eq_of_subset_of_card_le (hTsub q) (by omega)
      obtain ⟨r, hrB, hrq⟩ := exists_mem_ne hBone q
      obtain ⟨v, _, hv⟩ := mem_image.mp hrB
      have hvT : v.val ∈ T q := hTU.symm ▸ v.property
      obtain ⟨w, hw, hwv⟩ := mem_image.mp hvT
      have hwq : l w = q := (mem_filter.mp hw).2
      exact hrq (hv.symm.trans ((congrArg l (Subtype.ext hwv)).symm.trans hwq))
    have hfiber (q : ↥U) (hq : q ∈ B) :
        b * (inside a (T q)).card ≤ k * ((W q).card - 1) := by
      by_cases htwo : 2 ≤ (W q).card
      · have hnot : ¬ k * ((T q).card - 1) ≤ b * (inside a (T q)).card := by
          intro hd
          have hm := hminimal (T q) (by simpa [hWcard q] using htwo) hd
          exact (not_le_of_gt (hTproper q hq)) hm
        rw [← hWcard q]
        omega
      · have hWone : (W q).card = 1 := by
          have := hWpos q hq
          omega
        have hinside : inside a (T q) = ∅ := by
          ext e
          constructor
          · intro he
            obtain ⟨hne, he1, he2⟩ := mem_inside.mp he
            obtain ⟨x, hx, hxe⟩ := mem_image.mp he1
            obtain ⟨y, hy, hye⟩ := mem_image.mp he2
            have hle : (W q).card ≤ 1 := by omega
            have hxy : x = y := (card_le_one.mp hle) x hx y hy
            exact (hne (hxe.symm.trans ((congrArg Subtype.val hxy).trans hye))).elim
          · simp
        simp [hinside, hWone, hb0]
    have hNfiber (q : ↥U) :
        ((N.filter fun e ↦ l (g e).1 = q).image Subtype.val) = inside a (T q) := by
      ext e
      simp only [mem_image, mem_filter, mem_univ, true_and, N]
      constructor
      · rintro ⟨d, ⟨hd, hdq⟩, rfl⟩
        have hends := mem_inside.mp d.property
        refine mem_inside.mpr ⟨hends.1, ?_, ?_⟩
        · exact mem_image.mpr ⟨(g d).1, by simp [W, hdq], rfl⟩
        · exact mem_image.mpr ⟨(g d).2, by simp [W, ← hd, hdq], rfl⟩
      · intro he
        let d : ↥(inside a U) := ⟨e, mem_inside.mpr
          ⟨(mem_inside.mp he).1, hTsub q (mem_inside.mp he).2.1,
            hTsub q (mem_inside.mp he).2.2⟩⟩
        obtain ⟨x, hx, hxv⟩ := mem_image.mp (mem_inside.mp he).2.1
        obtain ⟨y, hy, hyv⟩ := mem_image.mp (mem_inside.mp he).2.2
        have hdx : (g d).1 = x := Subtype.ext hxv.symm
        have hdy : (g d).2 = y := Subtype.ext hyv.symm
        have hlx : l x = q := (mem_filter.mp hx).2
        have hly : l y = q := (mem_filter.mp hy).2
        refine ⟨d, ⟨?_, ?_⟩, rfl⟩
        · change l (g d).1 = l (g d).2
          rw [hdx, hdy, hlx, hly]
        · change l (g d).1 = q
          rw [hdx, hlx]
    have hNsum : ∑ q ∈ B, (inside a (T q)).card = N.card := by
      have h := card_eq_sum_card_fiberwise (s := N) (t := B)
        (f := fun e ↦ l (g e).1) (fun e he ↦ by
          exact mem_image_of_mem l (mem_univ (g e).1))
      rw [h]
      apply sum_congr rfl
      intro q _
      rw [← hNfiber q, card_image_of_injective _ Subtype.val_injective]
    have hinternal : b * N.card ≤ k * (U.card - B.card) := by
      rw [← hNsum, mul_sum, ← hranksum, mul_sum]
      exact sum_le_sum fun q hq ↦ hfiber q hq
    have htotal : N.card + C.card = (inside a U).card := by
      simpa [N, C] using
        filter_card_add_filter_neg_card_eq_card
          (s := (univ : Finset ↥(inside a U)))
          (p := fun e ↦ l (g e).1 = l (g e).2)
    have hsel : k * (U.card - 1) ≤ b * (N.card + C.card) := by
      rw [htotal]
      exact hdense
    have hBU : B.card ≤ U.card := by
      simpa [B] using (card_image_le : (univ.image l).card ≤ (univ : Finset ↥U).card)
    have honeB : 1 ≤ B.card := by omega
    have hbound : k * (U.card - 1) ≤ k * (U.card - B.card) + b * C.card := by
      calc
        _ ≤ b * N.card + b * C.card := by simpa [Nat.mul_add] using hsel
        _ ≤ k * (U.card - B.card) + b * C.card := Nat.add_le_add_right hinternal _
    have hsplit : U.card - 1 = (U.card - B.card) + (B.card - 1) := by omega
    rw [hsplit, Nat.mul_add] at hbound
    have hcross : k * (B.card - 1) ≤ b * C.card := Nat.le_of_add_le_add_left hbound
    simpa [B, C] using hcross
  letI : Nonempty ↥U := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe]
    omega)
  have hconn : Connected g univ := by
    intro l hl v w
    by_contra hvw
    let t := fun x ↦ if l x then v else w
    have hcross := hdensity t
    have hzero : (univ.filter fun e ↦
        t (g e).1 ≠ t (g e).2).card = 0 := by
      apply card_eq_zero.mpr
      ext e
      simp only [not_mem_empty, iff_false, mem_filter, mem_univ, true_and]
      simp [t, hl e (mem_univ e)]
    have hvw0 : v ≠ w := fun h ↦ hvw (congrArg l h)
    have htneq : t v ≠ t w := by
      cases hv : l v <;> cases hw : l w
      · exact (hvw (hv.trans hw.symm)).elim
      · simpa [t, hv, hw] using hvw0.symm
      · simpa [t, hv, hw] using hvw0
      · exact (hvw (hv.trans hw.symm)).elim
    have himage : 2 ≤ (univ.image t).card := by
      exact one_lt_card.mpr ⟨t v, mem_image_of_mem t (mem_univ v),
        t w, mem_image_of_mem t (mem_univ w), htneq⟩
    rw [hzero, mul_zero] at hcross
    have : 0 < k * ((univ.image t).card - 1) := Nat.mul_pos hk (by omega)
    omega
  obtain ⟨F, hF, hcount⟩ := shared_connections (S := ∅) (a := g)
    hconn hk (fun l _ ↦ hdensity l)
  refine ⟨U, hU, g, hedge, hconn, F, ?_, ?_⟩
  intro j
  simpa using hF j
  intro e
  simpa [copies] using hcount e

end
end RailBridge.Paired

/-!
# From an edge allowance to a rank allowance

For a sparse quotient, use the edge allowance directly.
A quotient of higher density has a part with enough connections for the trace bound.
Fuse this part and repeat the argument on the smaller partition.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → V × V} {x : I → E → Bool} {p : I → ℝ} {a : ℝ} {k b : ℕ}

private theorem inv_card {α : Type} [DecidableEq α] (f : V → α) :
    (univ.image (Function.invFun f ∘ f)).card = (univ.image f).card := by
  rw [← image_image]
  apply card_image_of_injOn
  intro u hu v hv he
  obtain ⟨y,_,rfl⟩ := mem_image.mp hu
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  simpa only [Function.apply_invFun_apply] using congrArg f he

omit [Fintype E] [DecidableEq E] in
private theorem trace_piece {J D α : Type} [Fintype J] [DecidableEq J]
    [Nonempty J] [DecidableEq α] [Fintype D] [DecidableEq D]
    {w : D → J × J} {d : D → E} {F : Fin k → Finset D}
    (hb : b < k) (hcon : Connected w univ)
    (hf : ∀ j, Connected w (F j))
    (hcount : ∀ e, (univ.filter fun j => e ∈ F j).card ≤ b)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hpair : ∀ e t, e ≠ t → ∑ i, p i * (shade (x i (d e)) * shade (x i (d t))) = 0)
    (l : I × Bool → J → α)
    (he : ∀ i j e, x i (d e) = j → l (i,j) (w e).1 = l (i,j) (w e).2) :
    (∑ m, p m.1 * (((univ.image (l m)).card - 1 : ℕ) : ℝ)) ≤
      ((Fintype.card J - 1 : ℕ) : ℝ) * ((b : ℝ) / k) := by
  have ht := trace_rank (f := id) (F := F) (S := ∅) (c := 0)
    (x := fun i => x i ∘ d)
    (l := fun m => Function.invFun (l m) ∘ l m)
    hcon (Classical.arbitrary J) hb (by simpa only [empty_union] using hf) (by simp)
    hcount zero_le_one hp
    (fun e t het _ _ => le_of_eq ((hpair e t het).trans (zero_mul _).symm))
    (fun _ _ => rfl) (fun i j e h => congrArg (Function.invFun _) (he i j e h))
  rw [hp1, image_id, card_univ, mul_comm _ (((Fintype.card J - 1 : ℕ) : ℝ))] at ht
  simpa only [inv_card, sub_zero, one_mul, zero_add] using ht

omit [DecidableEq V] in
private theorem dense_section {α : Type} [DecidableEq α]
    (hb : 0 < b) (hk : b < k)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hpair : ∀ e d, e ≠ d → (g e).1 ≠ (g e).2 → (g d).1 ≠ (g d).2 →
      ∑ i, p i * (shade (x i e) * shade (x i d)) = 0)
    (h : V → α) (f : I × Bool → V → α)
    (hc : ∀ m, ∀ e ∈ color (x m.1) m.2, f m (g e).1 = f m (g e).2)
    (hf : ∀ m u v, h u = h v → f m u = f m v)
    (hd : k * ((univ.image h).card - 1) <
      b * (univ.filter fun e => h (g e).1 ≠ h (g e).2).card) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (j : J → V),
      2 ≤ (univ.image (h ∘ j)).card ∧
      (∑ m, p m.1 * (((univ.image (f m ∘ j)).card - 1 : ℕ) : ℝ)) ≤
        (((univ.image (h ∘ j)).card - 1 : ℕ) : ℝ) * ((b : ℝ) / k) := by
  let Q := ↥(univ.image h)
  let H : V → Q := fun v => ⟨h v,mem_image_of_mem h (mem_univ v)⟩
  have hH : Function.Surjective H := by
    intro t
    obtain ⟨v,_,hv⟩ := mem_image.mp t.property
    exact ⟨v,Subtype.ext hv⟩
  let A (e : E) := (H (g e).1,H (g e).2)
  have hE : inside A univ = univ.filter fun e => h (g e).1 ≠ h (g e).2 := by
    ext e
    simp only [mem_inside, mem_univ, and_self, and_true, mem_filter, true_and]
    exact not_congr ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  have hn : 2 ≤ (univ.image h).card := by
    have ht := (Nat.zero_le _).trans_lt hd
    obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ht)
    exact one_lt_card.mpr ⟨_,mem_image_of_mem h (mem_univ (g e).1),
      _,mem_image_of_mem h (mem_univ (g e).2),(mem_filter.mp he).2⟩
  obtain ⟨U,hU,w,hw,hcon,F,hF,hcnt⟩ := dense_piece (a := A) (hb.trans hk) hb
    ⟨univ,by rw [card_univ,Fintype.card_coe]; exact hn,by
      rw [card_univ,Fintype.card_coe,hE]; exact hd.le⟩
  letI : Nonempty ↥U := (card_pos.mp (by omega : 0 < U.card)).to_subtype
  let j : ↥U → V := fun u => Function.invFun H u.val
  have hj (u : ↥U) : H (j u) = u.val := Function.rightInverse_invFun hH _
  have hjc : (univ.image (h ∘ j)).card = Fintype.card ↥U := by
    rw [card_image_of_injective,card_univ]
    exact fun u v huv => Subtype.ext ((hj u).symm.trans ((Subtype.ext huv).trans (hj v)))
  have hne (e : ↥(inside A U)) : (g e.val).1 ≠ (g e.val).2 :=
    fun ht => (mem_inside.mp e.property).1 (congrArg H ht)
  refine ⟨↥U,inferInstance,inferInstance,j,by rwa [hjc,Fintype.card_coe],?_⟩
  rw [hjc]
  refine trace_piece (d := Subtype.val) (x := x) hk hcon hF hcnt hp hp1
    (fun e t he => hpair _ _ (Subtype.val_injective.ne he) (hne e) (hne t))
    (fun m => f m ∘ j) ?_
  intro i y e hey
  have hl := congrArg Prod.fst (hw e)
  have hr := congrArg Prod.snd (hw e)
  refine (hf (i,y) _ (g e.val).1 ?_).trans
    ((hc (i,y) e.val (mem_filter.mpr ⟨mem_univ _,hey⟩)).trans (hf _ _ _ ?_))
  · exact congrArg Subtype.val ((hj _).trans hl)
  · exact congrArg Subtype.val ((hj _).trans hr).symm

omit [DecidableEq E] in
private theorem sparse_section {α : Type} [DecidableEq α]
    (hb : 0 < b) (hk : b < k)
    (hk2 : a * (k : ℝ)^2 ≤ (b : ℝ)^2)
    (ha : PartitionBounds (fun _ => g)
      (fun m : I × Bool => color (x m.1) m.2) (fun m => p m.1) (fun _ => a))
    (h : V → α) (f : I × Bool → V → α)
    (hc : ∀ m, ∀ e ∈ color (x m.1) m.2, f m (g e).1 = f m (g e).2)
    (hf : ∀ m u v, h u = h v → f m u = f m v)
    (hd : b * (univ.filter fun e => h (g e).1 ≠ h (g e).2).card ≤
      k * ((univ.image h).card - 1)) :
    (∑ m, p m.1 * (((univ.image (f m)).card - 1 : ℕ) : ℝ)) ≤
      (((univ.image h).card - 1 : ℕ) : ℝ) * ((b : ℝ) / k) := by
  let P := univ.filter fun e => h (g e).1 ≠ h (g e).2
  have hr := ha P (fun m => Function.invFun (f m) ∘ f m) (by
    intro m e he
    apply congrArg (Function.invFun (f m))
    rcases he with he | he
    · exact hc m e he
    · exact hf m _ _ (by simpa [P] using he))
  simp only [inv_card, sum_const, nsmul_eq_mul] at hr
  refine hr.trans ?_
  have hd' : (b : ℝ) * P.card ≤ (k : ℝ) * (((univ.image h).card - 1 : ℕ) : ℝ) := by
    exact_mod_cast hd
  have hk' : (0 : ℝ) < k := by exact_mod_cast hb.trans hk
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← mul_div_assoc, le_div_iff₀ hk']
  apply le_of_mul_le_mul_left _ (mul_pos hb' hk')
  linarith only [mul_le_mul_of_nonneg_left hk2
      (show (0 : ℝ) ≤ P.card * (b : ℝ) by positivity),
    mul_le_mul_of_nonneg_right hd' (sq_nonneg (b : ℝ))]

/-- If the signs on distinct nonloop edges have zero correlation, an edge
allowance of at most (b / k)² gives a rank allowance of b / k. -/
theorem rank_of_allowance
    (hb : 0 < b) (hk : b < k)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hpair : ∀ e d, e ≠ d → (g e).1 ≠ (g e).2 → (g d).1 ≠ (g d).2 →
      ∑ i, p i * (shade (x i e) * shade (x i d)) = 0)
    (hk2 : a * (k : ℝ)^2 ≤ (b : ℝ)^2)
    (ha : PartitionBounds (fun _ => g)
      (fun m : I × Bool => color (x m.1) m.2) (fun m => p m.1) (fun _ => a)) :
    RankBound g (fun m : I × Bool => color (x m.1) m.2) (fun m => p m.1)
      ((b : ℝ) / k) := by
  intro α _ h f hc hf
  induction hn : (univ.image h).card - 1 using Nat.strong_induction_on
      generalizing α with
  | h n ih =>
    by_cases hd : b * (univ.filter fun e => h (g e).1 ≠ h (g e).2).card ≤ k * n
    · rw [← hn] at hd ⊢
      exact sparse_section hb hk hk2 ha h f hc hf hd
    rw [← hn] at hd
    obtain ⟨J,_,_,j,hj,ht⟩ := dense_section hb hk hp hp1 hpair h f hc hf (lt_of_not_ge hd)
    have hsum (l : V → α) := fuseLabels_rank j id (fun v => Or.inr ⟨v,rfl⟩)
      (let u : J := Classical.arbitrary J; ⟨u,j u,rfl⟩) l
    simp only [Function.comp_id] at hsum
    have hlt : (univ.image (fuseLabels j h)).card - 1 < n := by
      have he : (univ.image h).card - 1 = (univ.image (h ∘ j)).card - 1 +
          ((univ.image (fuseLabels j h)).card - 1) := by exact_mod_cast hsum h
      omega
    have hr := ih _ hlt (fuseLabels j h) (fun m => fuseLabels j (f m))
      (fun m e he => by simp only [fuseLabels, hc m e he])
      (fun m => fuseLabels_coarse j (hf m)) rfl
    rw [← hn, hsum h, add_mul]
    refine le_trans ?_ (add_le_add ht hr)
    rw [← sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun m _ => ?_)
    rw [hsum (f m),mul_add]

#print axioms rank_of_allowance

/-- The same coefficient compares the mean cost of the two repairs to a minimum tree. -/
theorem rank_fee {w : E → ℝ} {z : ℝ}
    (hg : Connected g univ) (hw : ∀ e, 0 ≤ w e)
    (hp : ∀ i, 0 ≤ p i) (hz : 0 ≤ z)
    (hr : RankBound g (fun m : I × Bool => color (x m.1) m.2) (fun m => p m.1) z) :
    (∑ i, p i * (fee g w (color (x i) true) + fee g w (color (x i) false))) ≤
      z * fee g w ∅ := by
  obtain ⟨T,hT,ht⟩ := fee_attained (w := w) (X := ∅) hg
  let b (e : E) := if e ∈ T then z else 0
  have hpaid := hr.partition (b := b) (by
    intro P f hf
    have hle : (univ.image f).card - 1 ≤ (T ∩ P).card :=
      connected_rank_on hT f fun e h => hf e (h.resolve_left (by simp))
    unfold b
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hz)
  obtain ⟨U,hU,hcost⟩ := joint_fee (fun _ => hg)
    (fun m : I × Bool => hp m.1) hpaid w hw
  have he : (∑ e, b e * w e) = z * fee g w ∅ := by
    rw [ht,Finset.mul_sum]
    simp only [b,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  refine le_trans ?_ (hcost.trans_eq he)
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (fee_le hg (hU (i,true))) (fee_le hg (hU (i,false)))) (hp i)

#print axioms rank_fee

end
end RailBridge.Paired
