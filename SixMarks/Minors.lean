import FiveMarks.Profiles

/-!
# Tests of equality patterns on five of the six marks

Each term uses two binary minors and the coefficient of a singleton.
The list of terms is a sufficient test. The proof checks it against
the five equations for each of the sixteen-bit coefficient lists.
-/

namespace RailBridge.SixMarks
open Finset

open FiveMarks

private def position : Fin 15 → Fin 5 → Fin 5 :=
  ![![0,1,2,3,4],
    ![0,1,2,4,3],
    ![0,1,3,4,2],
    ![0,2,1,3,4],
    ![0,2,1,4,3],
    ![0,2,3,4,1],
    ![0,3,1,2,4],
    ![0,3,1,4,2],
    ![0,3,2,4,1],
    ![0,4,1,2,3],
    ![0,4,1,3,2],
    ![0,4,2,3,1],
    ![1,2,3,4,0],
    ![1,3,2,4,0],
    ![1,4,2,3,0]]

private def minor (x y : Fin 5 → ℕ) (i j : Fin 5) : ℕ :=
  (x i &&& y j) ^^^ (x j &&& y i)

/-- Each term uses one order of the two pairs and one singleton. -/
private def term (u : ℕ) (z : Fin 16 → ℕ) (t : Fin 30) : ℕ :=
  let r := position ⟨t.val / 2,by omega⟩
  let p := minor ![u,0,z 0,z 2,z 4] ![0,u,z 1,z 3,z 5]
  let q := minor ![z 6,z 8,u,0,z 10] ![z 7,z 9,0,u,z 11]
  let h := ![z 12,z 13,z 14,z 15,u] (r 4)
  if t.val % 2 = 0 then p (r 0) (r 1) &&& q (r 2) (r 3) &&& h
  else p (r 2) (r 3) &&& q (r 0) (r 1) &&& h

/-- An odd sum in one of these lists suffices. The lists collect
terms under interchanges of the two marks of a common color. -/
private def sums : Fin 15 → List (List (Fin 30))
  | 0 => [[0]]
  | 1 => [[0,4],[2],[3],[1,5],[16,26]]
  | 2 => [[0,2],[4],[5],[1,3],[10,24]]
  | 3 => [[0,1,12,13],[6],[7],[2,16,19,23],[3,17,18,22],[4,14,24,29],[5,15,25,28]]
  | 4 => [[0,13,17,22],[8],[7,11],[14,29],[1,12,16,23],[2,3,18,19],[5,21,25,26]]
  | 5 => [[0,2,13,19],[11],[5,25],[6,8],[1,3,12,18],[14,20,27,29],[16,17,22,23]]
  | 6 => [[0,1,6,7],[12],[13],[2,8,26,29],[3,9,27,28],[4,10,21,23],[5,11,20,22]]
  | 7 => [[0,7,11,22],[14],[8,29],[13,17],[1,6,10,23],[3,19,24,27],[4,5,20,21]]
  | 8 => [[0,4,7,21],[17],[3,27],[12,14],[1,5,6,20],[8,18,25,29],[10,11,22,23]]
  | 9 => [[0,6,27,28],[19],[12,25],[21,23],[1,7,26,29],[2,3,8,9],[5,11,14,16]]
  | 10 => [[0,12,25,28],[21],[6,27],[19,23],[1,13,24,29],[3,8,10,17],[4,5,14,15]]
  | 11 => [[0,28],[22],[23],[1,29],[18,20]]
  | 12 => [[0,2,6,8],[25],[5,11],[13,19],[1,3,7,9],[15,17,21,23],[26,27,28,29]]
  | 13 => [[0,4,12,14],[27],[3,17],[7,21],[1,5,13,15],[9,11,19,23],[24,25,28,29]]
  | _ => [[0,22],[28],[29],[1,23],[9,15]]

private def parity (u : ℕ) (z : Fin 16 → ℕ) (l : List (Fin 30)) :=
  l.foldr (fun t a => term u z t ^^^ a) 0

def test (u : ℕ) (z : Fin 16 → ℕ) (w : Fin 15) : ℕ :=
  anyBit (sums w) (parity u z)

private def choices :=
  [directions 3 5 7,directions 3 6 7,directions 3 7 5,
    directions 3 7 6,directions 5 6 7,directions 5 7 3,
    directions 7 3 5,directions 7 3 6,directions 7 6 3,
    directions 7 6 5]

private theorem valid (T) (h : T ∈ choices) : basis T := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> unfold basis <;> decide +kernel

private theorem check : ∀ t, test (full 16) (fun i => column 16 i.val) t &&&
    passes choices (word t) = test (full 16) (fun i => column 16 i.val) t := by
  decide +kernel

private theorem term_eq {u v i j : ℕ} {z y : Fin 16 → ℕ}
    (hu : u.testBit i = v.testBit j) (hz : ∀ k, (z k).testBit i = (y k).testBit j)
    (t : Fin 30) : (term u z t).testBit i = (term v y t).testBit j := by
  have a (k : Fin 5) :
      (![u,0,z 0,z 2,z 4] k).testBit i = (![v,0,y 0,y 2,y 4] k).testBit j := by
    fin_cases k <;> simp [hz,hu]
  have b (k : Fin 5) :
      (![0,u,z 1,z 3,z 5] k).testBit i = (![0,v,y 1,y 3,y 5] k).testBit j := by
    fin_cases k <;> simp [hz,hu]
  have c (k : Fin 5) :
      (![z 6,z 8,u,0,z 10] k).testBit i = (![y 6,y 8,v,0,y 10] k).testBit j := by
    fin_cases k <;> simp [hz,hu]
  have d (k : Fin 5) :
      (![z 7,z 9,0,u,z 11] k).testBit i = (![y 7,y 9,0,v,y 11] k).testBit j := by
    fin_cases k <;> simp [hz,hu]
  have e (k : Fin 5) :
      (![z 12,z 13,z 14,z 15,u] k).testBit i = (![y 12,y 13,y 14,y 15,v] k).testBit j := by
    fin_cases k <;> simp [hz,hu]
  unfold term
  dsimp only
  split <;> simp only [minor,Nat.testBit_and,Nat.testBit_xor,a,b,c,d,e]

theorem test_sound (z : Input) {y : Fin 16 → ℕ} {u i : ℕ}
    (hu : u.testBit i = true) (hy : ∀ k, (y k).testBit i = z k)
    {t : Fin 15} (h : (test u y t).testBit i = true) :
    ∃ T, basis T ∧ detects z (word t) T := by
  obtain ⟨j,hj,hz⟩ := index_bits z
  apply passes_sound (B := choices) valid z hj hz
  have aux (l : List (Fin 30)) :
      (parity u y l).testBit i = (parity (full 16) (fun k => column 16 k.val) l).testBit j := by
    induction l with
    | nil => simp [parity]
    | cons a l ih =>
      have ht := term_eq (z := y) (y := fun k => column 16 k.val) (hu.trans (full_on hj).symm)
        (fun k => (hy k).trans (hz k).symm) a
      unfold parity at ih ⊢
      simp only [List.foldr_cons,Nat.testBit_xor,ht,ih]
  obtain ⟨a,ha,hp⟩ := (anyBit_iff _ _ i).mp h
  have ht : (test (full 16) (fun k => column 16 k.val) t).testBit j = true :=
    (anyBit_iff _ _ j).mpr ⟨a,ha,(aux a).symm.trans hp⟩
  have he := congrArg (fun r : ℕ => r.testBit j) (check t)
  simpa [Nat.testBit_and,ht] using he

#print axioms test_sound

end RailBridge.SixMarks
