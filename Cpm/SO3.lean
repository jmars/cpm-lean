/-
  Cpm/SO3.lean — the sl2 core of the SO(3) continuous rung (U1 of
  handoff-so3-plan §5/§7).

  The rung is built ALGEBRAICALLY: `sl2` over the scalars ℚ(i) of `Cpm/C.lean`,
  with the rung as a module `SymL l` of the monomials `x^(2l-k) y^k` of the
  degree-`2l` polynomials (dimension `2l+1`, so `l = 3` is the 7 of
  geometry-lean's Phase Z). Nothing here is a Lie group, a manifold, or a
  topology: `sl2(ℚ(i))` is three matrices and their commutators, and the
  sl2 ↔ SO(3) link is [INTERPRETATION] (handoff-so3-plan §2/§10).

  What this file proves (the U1 theorem list):
  - `sl2E`/`sl2F`/`sl2H` with `sl2_comm_ef`, `sl2_comm_he`, `sl2_comm_hf`:
    `[e,f] = h`, `[h,e] = 2e`, `[h,f] = -2f`, entrywise over ℚ(i);
  - `SymL` and `symL_dim`: the carrier has dimension `2l+1` (core Lean has no
    `List.finRange_length`, so this is the three-line induction on
    `List.finRange_succ`);
  - the action `sl2E_act`/`sl2F_act`/`sl2H_act`, the coefficient form of
    `E·m_k = k·m_(k-1)`, `F·m_k = (2l-k)·m_(k+1)`, `H·m_k = (2l-2k)·m_k`;
  - the representation property `sl2_rep_comm_ef`/`_he`/`_hf`: the action's
    commutators are the basis commutators' action, entrywise — the key scalar
    identity being `(2l-k)(k+1) - k(2l-k+1) = 2l-2k`.

  Not here (U2): `sl2_irred_7` and its falsifier arm `so2_lines_7`.

  Why the coefficients are `Int` cast into `Rat`: the weight `2l-2k` is
  NEGATIVE for `k > l`, so a `Nat` form would truncate and the action would no
  longer be a representation (measured on the `[h,e] = 2e` identity: `Nat`
  subtraction silently drops the sign). Over `Int` every coefficient is exact,
  and the scalar identities are `omega` goals once the products are
  distributed — `rat_ring` cannot reorder a sum, so it cannot cancel the `qk`
  terms a general-`l` proof needs; the `Int` route is the one that closes
  (falsify-first: `notes/probes/falsify-so3.{py,lean}`).
-/
import Cpm.Instance

set_option linter.unusedSimpArgs false

namespace Cpm

/-! ## 1. The basis of sl2 over ℚ(i) -/

/-- `e = [[0,1],[0,0]]`. -/
def sl2E : Mat (Fin 2) (Fin 2) := fun i j => if i = 0 ∧ j = 1 then C.one else C.zero

/-- `f = [[0,0],[1,0]]`. -/
def sl2F : Mat (Fin 2) (Fin 2) := fun i j => if i = 1 ∧ j = 0 then C.one else C.zero

/-- `h = [[1,0],[0,-1]]`. -/
def sl2H : Mat (Fin 2) (Fin 2) :=
  fun i j => if i = 0 ∧ j = 0 then C.one else if i = 1 ∧ j = 1 then C.neg C.one else C.zero

/-- A `Fin 2` is `0` or `1` — the case split every entrywise proof needs (core
Lean has no `fin_cases`). -/
theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- The enumeration `fin2` of `Cpm/Instance.lean` is the literal list `[0, 1]`,
so an entrywise proof can compute the two summands. -/
theorem fin2_eq : fin2 = [0, 1] := by decide

/-- Unfold the two matrix products at concrete indices: the `if`s are decided
by computation (their conditions are ground propositions about `Fin 2`). -/
macro "sl2_entry" : tactic =>
  `(tactic| simp (config := { decide := true }) only [mcomp, fin2_eq, sl2E, sl2F, sl2H,
      sumL, List.map_cons, List.map_nil, sumL_cons, sumL_nil])

/-- `[e,f] = h`. -/
theorem sl2_comm_ef (i j : Fin 2) :
    C.sub (mcomp fin2 sl2E sl2F i j) (mcomp fin2 sl2F sl2E i j) = sl2H i j := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    (sl2_entry; rat_ring)

/-- `[h,e] = 2e`, with `2e` written as `e + e` (the scalar field has no
`Nat`-smul and `e + e` is what the entrywise computation produces). -/
theorem sl2_comm_he (i j : Fin 2) :
    C.sub (mcomp fin2 sl2H sl2E i j) (mcomp fin2 sl2E sl2H i j)
      = C.add (sl2E i j) (sl2E i j) := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    (sl2_entry; rat_ring)

/-- `[h,f] = -2f`. -/
theorem sl2_comm_hf (i j : Fin 2) :
    C.sub (mcomp fin2 sl2H sl2F i j) (mcomp fin2 sl2F sl2H i j)
      = C.neg (C.add (sl2F i j) (sl2F i j)) := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    (sl2_entry; rat_ring)

/-! ## 2. The carrier -/

/-- `SymL l` is the space of degree-`2l` monomials `x^(2l-k) y^k`: a vector of
`2l+1` coefficients, the `k`-th being the coefficient of `y^k`. Dimension
`2l+1`, so `l = 3` is the rung of dimension 7. -/
abbrev SymL (l : Nat) : Type := Fin (2*l+1) → C

/-- `dim SymL l = 2l+1`. Core Lean has no `List.finRange_length`, so this is
the induction on `List.finRange_succ`. -/
theorem symL_dim (l : Nat) : (List.finRange (2*l+1)).length = 2*l+1 := by
  have key : ∀ n : Nat, (List.finRange n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [List.finRange_succ]
        simp [ih]
  exact key (2*l+1)

/-! ## 3. The action

The coefficient form of the differential operators on the monomial basis:
`(E v) j = (j+1) v (j+1)` is `E m_k = k m_(k-1)` read at the output index
`j = k-1`, `(F v) j = (2l-j+1) v (j-1)` is `F m_k = (2l-k) m_(k+1)` read at
`j = k+1` (its coefficient comes from the SOURCE index `j-1`), and `H` is
diagonal with weight `2l-2j`. -/

/-- The index `k-1`, for `k ≠ 0`. -/
def symLpred {l : Nat} (k : Fin (2*l+1)) (_h : k.val ≠ 0) : Fin (2*l+1) :=
  ⟨k.val - 1, by have := k.isLt; omega⟩

/-- The index `k+1`, for `k ≠ 2l`. -/
def symLsucc {l : Nat} (k : Fin (2*l+1)) (_h : k.val ≠ 2*l) : Fin (2*l+1) :=
  ⟨k.val + 1, by have := k.isLt; omega⟩

theorem symLpred_val {l : Nat} (k : Fin (2*l+1)) (h : k.val ≠ 0) :
    (symLpred k h).val = k.val - 1 := rfl

theorem symLsucc_val {l : Nat} (k : Fin (2*l+1)) (h : k.val ≠ 2*l) :
    (symLsucc k h).val = k.val + 1 := rfl

/-- `k-1` then `+1` is `k` again. -/
theorem symLpred_succ {l : Nat} (k : Fin (2*l+1)) (_h : k.val ≠ 2*l)
    (h' : (symLsucc k _h).val ≠ 0) : symLpred (symLsucc k _h) h' = k := by
  apply Fin.ext
  show (symLsucc k _h).val - 1 = k.val
  rw [symLsucc_val]
  omega

/-- `k+1` then `-1` is `k` again. -/
theorem symLsucc_pred {l : Nat} (k : Fin (2*l+1)) (h : k.val ≠ 0)
    (h' : (symLpred k h).val ≠ 2*l) : symLsucc (symLpred k h) h' = k := by
  apply Fin.ext
  show (symLpred k h).val + 1 = k.val
  rw [symLpred_val]
  omega

theorem symLsucc_val_int {l : Nat} (k : Fin (2*l+1)) (h : k.val ≠ 2*l) :
    ((symLsucc k h).val : Int) = (k.val : Int) + 1 := by
  rw [symLsucc_val]
  omega

theorem symLpred_val_int {l : Nat} (k : Fin (2*l+1)) (h : k.val ≠ 0) :
    ((symLpred k h).val : Int) = (k.val : Int) - 1 := by
  rw [symLpred_val]
  omega

/-- The weight `2l-2k` of `m_k`, exact as an integer (it is negative past the
middle of the rung, which is why the coefficients are not `Nat`s). -/
def sl2Weight (l : Nat) (k : Fin (2*l+1)) : Int := 2 * (l : Int) - 2 * (k.val : Int)

/-- The coefficient `2l-k` by which `F` raises the monomial `m_k`. -/
def sl2Raise (l : Nat) (k : Fin (2*l+1)) : Int := 2 * (l : Int) - (k.val : Int)

/-- `E` lowers the exponent of `y`: `(E v) j = (j+1) · v (j+1)`, zero at
`j = 2l` (there `E m_(2l+1)` does not exist and the monomial `m_(2l)` is killed
by `E`). -/
def sl2E_act (l : Nat) (v : SymL l) : SymL l :=
  fun j => if h : j.val = 2*l then C.zero
           else C.mul (C.ofRat (((symLsucc j h).val : Int) : Rat)) (v (symLsucc j h))

/-- `F` raises the exponent of `y`: `(F v) j = (2l-(j-1)) · v (j-1)`, zero at
`j = 0`. The coefficient is read from the SOURCE index `j-1`, which is exactly
`F m_k = (2l-k) m_(k+1)`. -/
def sl2F_act (l : Nat) (v : SymL l) : SymL l :=
  fun j => if h : j.val = 0 then C.zero
           else C.mul (C.ofRat ((sl2Raise l (symLpred j h) : Int) : Rat)) (v (symLpred j h))

/-- `H` is diagonal: `(H v) j = (2l-2j) · v j`. -/
def sl2H_act (l : Nat) (v : SymL l) : SymL l :=
  fun j => C.mul (C.ofRat ((sl2Weight l j : Int) : Rat)) (v j)

theorem sl2E_act_apply {l : Nat} (v : SymL l) (j : Fin (2*l+1)) (h : j.val ≠ 2*l) :
    sl2E_act l v j
      = C.mul (C.ofRat (((symLsucc j h).val : Int) : Rat)) (v (symLsucc j h)) := by
  simp only [sl2E_act, dite_eq_right h]

theorem sl2E_act_last {l : Nat} (v : SymL l) (j : Fin (2*l+1)) (h : j.val = 2*l) :
    sl2E_act l v j = C.zero := by
  simp only [sl2E_act, dite_eq_left h]

theorem sl2F_act_apply {l : Nat} (v : SymL l) (j : Fin (2*l+1)) (h : j.val ≠ 0) :
    sl2F_act l v j
      = C.mul (C.ofRat ((sl2Raise l (symLpred j h) : Int) : Rat)) (v (symLpred j h)) := by
  simp only [sl2F_act, dite_eq_right h]

theorem sl2F_act_first {l : Nat} (v : SymL l) (j : Fin (2*l+1)) (h : j.val = 0) :
    sl2F_act l v j = C.zero := by
  simp only [sl2F_act, dite_eq_left h]

/-! ## 4. The representation property

The three commutators of the ACTION are the action of the three commutators of
the BASIS. Each proof normalizes the composition of two coefficient-shifts into
one scalar times a single vector entry, and closes the scalar identity over
`Int` with `omega` after the products are distributed. The normalizing lemmas
take their scalars as `Int`s, so the left-hand side of each identity is a
single `Int` cast — which is what makes the final step `Rat.intCast_inj` plus
the `Int` identity, with no cast-normalization left to guess at. -/

/-- A difference of two coefficient-shifts against one vector entry is a single
scalar times that entry. -/
theorem cpm_sub_mul {a b c' d : Int} (x : C) :
    C.sub (C.mul (C.ofRat (a : Rat)) (C.mul (C.ofRat (b : Rat)) x))
          (C.mul (C.ofRat (c' : Rat)) (C.mul (C.ofRat (d : Rat)) x))
      = C.mul (C.ofRat ((a * b - c' * d : Int) : Rat)) x := by rat_ring

/-- The same at the top of the rung, where the first term is killed. -/
theorem cpm_zero_sub_mul {c' d : Int} (x : C) :
    C.sub C.zero (C.mul (C.ofRat (c' : Rat)) (C.mul (C.ofRat (d : Rat)) x))
      = C.mul (C.ofRat ((0 - c' * d : Int) : Rat)) x := by rat_ring

/-- ... and at the bottom, where the second term is killed. -/
theorem cpm_sub_mul_zero {a b : Int} (x : C) :
    C.sub (C.mul (C.ofRat (a : Rat)) (C.mul (C.ofRat (b : Rat)) x)) C.zero
      = C.mul (C.ofRat ((a * b - 0 : Int) : Rat)) x := by rat_ring

/-- `2x` as a single scalar, for `[h,e] = 2e`. -/
theorem cpm_add_mul {b : Int} (x : C) :
    C.add (C.mul (C.ofRat (b : Rat)) x) (C.mul (C.ofRat (b : Rat)) x)
      = C.mul (C.ofRat ((b + b : Int) : Rat)) x := by rat_ring

/-- `-2x` as a single scalar, for `[h,f] = -2f`. -/
theorem cpm_neg_add_mul {b : Int} (x : C) :
    C.neg (C.add (C.mul (C.ofRat (b : Rat)) x) (C.mul (C.ofRat (b : Rat)) x))
      = C.mul (C.ofRat ((-(b + b) : Int) : Rat)) x := by
  rat_ring

/-- The scalar identity behind `[E,F] = H`: with `q = 2l-k`,
`q (k+1) - (q+1) k = q - k`. -/
theorem sl2_key (q k : Int) : q * (k + 1) - (q + 1) * k = q - k := by
  rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul]
  omega

/-- `(j+1)(2l-j) - (2l-j+1) j = 2l-2j` — the identity that makes the `E`/`F`
commutator diagonal with the weight of `H`. -/
theorem sl2_key_ef (l j : Int) :
    (j + 1) * (2*l - j) - (2*l - (j - 1)) * j = 2*l - 2*j := by
  rw [show 2*l - (j - 1) = 2*l - j + 1 from by omega]
  rw [Int.mul_comm (j + 1) (2*l - j)]
  have h := sl2_key (2*l - j) j
  rw [h]
  omega

/-- The same at the top of the rung, `j = 2l`, where `E` kills the entry. -/
theorem sl2_key_ef_last (l j : Int) (h : j = 2*l) :
    0 - (2*l - (j - 1)) * j = 2*l - 2*j := by
  subst h
  rw [show 2*l - (2*l - 1) = 1 from by omega, Int.one_mul]
  omega

/-- ... and at the bottom, `j = 0`, where `F` kills the entry. -/
theorem sl2_key_ef_first (l j : Int) (h : j = 0) :
    (j + 1) * (2*l - j) - 0 = 2*l - 2*j := by
  subst h
  simp

/-- The scalar identity behind `[H,E] = 2E`: the weight of `j+1` is the weight
of `j` minus two, so the commutator is `2·(j+1)`. -/
theorem sl2_key_he (l j : Int) :
    (2*l - 2*j) * (j + 1) - (j + 1) * (2*l - 2*(j + 1)) = (j + 1) + (j + 1) := by
  rw [show 2*l - 2*(j+1) = 2*l - 2*j - 2 from by omega]
  rw [Int.mul_sub]
  rw [Int.mul_comm (j+1) (2*l - 2*j)]
  omega

/-- The scalar identity behind `[H,F] = -2F`. -/
theorem sl2_key_hf (l j : Int) :
    (2*l - 2*j) * (2*l - (j - 1)) - (2*l - (j - 1)) * (2*l - 2*(j - 1))
      = -((2*l - (j - 1)) + (2*l - (j - 1))) := by
  rw [show 2*l - 2*(j-1) = (2*l - 2*j) + 2 from by omega]
  rw [Int.mul_add]
  rw [Int.mul_comm (2*l - (j-1)) (2*l - 2*j)]
  omega

/-- `[E,F] = H` on `SymL l`, entrywise. -/
theorem sl2_rep_comm_ef (l : Nat) (v : SymL l) (j : Fin (2*l+1)) :
    C.sub (sl2E_act l (sl2F_act l v) j) (sl2F_act l (sl2E_act l v) j)
      = sl2H_act l v j := by
  by_cases hE : j.val = 2*l
  · by_cases hF : j.val = 0
    · -- both boundary kills: the weight is 0 because `j = 2l = 0`
      have hj : (j.val : Int) = 0 := by rw [hF]; norm_cast
      have hl : 2 * (l : Int) = (j.val : Int) := by rw [hE]; norm_cast
      have hw : sl2Weight l j = 0 := by simp only [sl2Weight, hj, hl]; omega
      simp only [sl2E_act_last (sl2F_act l v) j hE, sl2F_act_first (sl2E_act l v) j hF,
        sl2H_act, hw]
      rat_ring
    · -- `E` kills `j`, `F` does not
      have h' : (symLpred j hF).val ≠ 2*l := by rw [symLpred_val]; omega
      have hj : (j.val : Int) = 2 * (l : Int) := by rw [hE]; norm_cast
      simp only [sl2E_act_last (sl2F_act l v) j hE,
        sl2F_act_apply (sl2E_act l v) j hF, sl2E_act_apply v (symLpred j hF) h',
        symLsucc_pred j hF h', sl2Raise, symLpred_val_int j hF, sl2H_act, sl2Weight]
      rw [cpm_zero_sub_mul]
      congr 1
      congr 1
      rw [Rat.intCast_inj]
      exact sl2_key_ef_last (l : Int) (j.val : Int) hj
  · by_cases hF : j.val = 0
    · -- `F` kills `j`, `E` does not
      have hne : (symLsucc j hE).val ≠ 0 := by rw [symLsucc_val]; omega
      have hj : (j.val : Int) = 0 := by rw [hF]; norm_cast
      simp only [sl2F_act_first (sl2E_act l v) j hF,
        sl2E_act_apply (sl2F_act l v) j hE, sl2F_act_apply v (symLsucc j hE) hne,
        symLpred_succ j hE hne, sl2Raise, symLsucc_val_int j hE, sl2H_act, sl2Weight]
      rw [cpm_sub_mul_zero]
      congr 1
      congr 1
      rw [Rat.intCast_inj]
      exact sl2_key_ef_first (l : Int) (j.val : Int) hj
    · -- the general case
      have hne : (symLsucc j hE).val ≠ 0 := by rw [symLsucc_val]; omega
      have h' : (symLpred j hF).val ≠ 2*l := by rw [symLpred_val]; omega
      simp only [sl2E_act_apply (sl2F_act l v) j hE, sl2F_act_apply v (symLsucc j hE) hne,
        sl2F_act_apply (sl2E_act l v) j hF, sl2E_act_apply v (symLpred j hF) h',
        symLpred_succ j hE hne, symLsucc_pred j hF h',
        symLsucc_val_int j hE, sl2Raise, symLpred_val_int j hF, sl2H_act, sl2Weight]
      rw [cpm_sub_mul]
      congr 1
      congr 1
      rw [Rat.intCast_inj]
      exact sl2_key_ef (l : Int) (j.val : Int)

/-- `[H,E] = 2E` on `SymL l`, entrywise. -/
theorem sl2_rep_comm_he (l : Nat) (v : SymL l) (j : Fin (2*l+1)) :
    C.sub (sl2H_act l (sl2E_act l v) j) (sl2E_act l (sl2H_act l v) j)
      = C.add (sl2E_act l v j) (sl2E_act l v j) := by
  by_cases hE : j.val = 2*l
  · -- `E` kills `j` on both sides
    simp only [sl2E_act_last v j hE, sl2E_act_last (sl2H_act l v) j hE, sl2H_act]
    rat_ring
  · simp only [sl2H_act, sl2Weight, sl2E_act_apply v j hE,
      sl2E_act_apply (sl2H_act l v) j hE, symLsucc_val_int j hE]
    rw [cpm_sub_mul, cpm_add_mul]
    congr 1
    congr 1
    rw [Rat.intCast_inj]
    exact sl2_key_he (l : Int) (j.val : Int)

/-- `[H,F] = -2F` on `SymL l`, entrywise. -/
theorem sl2_rep_comm_hf (l : Nat) (v : SymL l) (j : Fin (2*l+1)) :
    C.sub (sl2H_act l (sl2F_act l v) j) (sl2F_act l (sl2H_act l v) j)
      = C.neg (C.add (sl2F_act l v j) (sl2F_act l v j)) := by
  by_cases hF : j.val = 0
  · -- `F` kills `j` on both sides
    simp only [sl2F_act_first v j hF, sl2F_act_first (sl2H_act l v) j hF, sl2H_act]
    rat_ring
  · simp only [sl2H_act, sl2Weight, sl2F_act_apply v j hF,
      sl2F_act_apply (sl2H_act l v) j hF, sl2Raise, symLpred_val_int j hF]
    rw [cpm_sub_mul, cpm_neg_add_mul]
    congr 1
    congr 1
    rw [Rat.intCast_inj]
    exact sl2_key_hf (l : Int) (j.val : Int)

end Cpm
