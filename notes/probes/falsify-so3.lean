/-
  The U1 falsifier for the SO(3) rung (handoff-so3-plan §5(1), §5(4), §6) —
  the Lean half, at the grain core Lean can actually decide.

  Five families, each able to go RED:

  1. THE BASIS (0/±1 entries).  `e = [[0,1],[0,0]]`, `f = [[0,0],[1,0]]`,
     `h = [[1,0],[0,-1]]` over the literal enumeration `[0, 1]` of `Fin 2`,
     with the three commutators proved ENTRYWISE — `[e,f] = h`, `[h,e] = 2e`,
     `[h,f] = -2f` — and the WRONG orientation of each refused at the entry
     where it differs.  Every product here is of 0, 1 and -1, so `C.one_mul`,
     `C.zero_mul` and the `Rat` lemmas discharge it; no rational arithmetic is
     evaluated (`Rat`'s operations are `@[irreducible]`, MEASURED in stage 1).

  2. THE WEIGHT IDENTITY (the key computation of `sl2_rep_comm_ef`).  With
     `w k = 2l - k` and weight `2l - 2k`, the composition `E(F v)` has
     coefficient `w k * (k+1)` and `F(E v)` has `k * w (k+1)`, so the
     commutator picks up `(2l-k)(k+1) - k(2l-k+1) = 2l-2k`.  Decided for
     l = 3 over all seven indices, and REFUTED with `k+1` in place of `k` —
     the coefficient a wrong `E` would need.

  3. THE CENSUS.  `SymL l` has dimension 1, 3, 5, 7 for l = 0..3.

  4. THE ROUTE OF `sl2_irred_7`, at the integer grain: the seven weights
     `6-2k` are DISTINCT; the Lagrange product `prod_{i != k} (w_j - w_i)`
     vanishes on every other coordinate and is NONZERO at `j = k` (the char-0
     denominator the projector divides by); and the kill step's diagonal entry
     `w_j - w_m` vanishes exactly at `j = m`.  Each arm has its mutation:
     repeating a weight makes the denominator vanish, which is what the
     distinctness buys.

  5. THE SAME ARMS, l-GENERAL (U3: the theorem is now `sl2_irred`, for every
     `l`).  The weight identity, the distinctness of the `2l+1` weights, the
     kill step's diagonal and the Lagrange product's vanishing/non-vanishing are
     checked over `Int` for EVERY `l <= 5` — a `Nat` form would truncate exactly
     the negative weights (`2l-2k < 0` for `k > l`), so the arithmetic here is
     `Int`.  The l = 3 mutation (a repeated weight) is joined by the l-general
     one (`w_1 := w_2`, for every `l >= 1`), so family 5 can go RED at every l.

  These are computations over `Nat` and over 0/±1 matrices, i.e. things the
  kernel CAN decide; the representation-theoretic arms (rank 7 vs the Cartan's
  split into lines, and the drop-E mutation) live in `falsify-so3.py` for the
  reason above.  Run by `scripts/cpm-check.sh` rule 7.
-/
import Cpm

set_option linter.unusedSimpArgs false

/-! ## 1. The basis of sl2 over the literal enumeration `[0, 1]` -/

/-- The literal two-element enumeration (not `List.finRange`, see the header of
`falsify-orientation.lean`). -/
def probeBasis : List (Fin 2) := [0, 1]

def probeE : Mat (Fin 2) (Fin 2) := fun i j => if i = 0 ∧ j = 1 then C.one else C.zero

def probeF : Mat (Fin 2) (Fin 2) := fun i j => if i = 1 ∧ j = 0 then C.one else C.zero

def probeH : Mat (Fin 2) (Fin 2) :=
  fun i j => if i = 0 ∧ j = 0 then C.one else if i = 1 ∧ j = 1 then C.neg C.one else C.zero

/-- A `Fin 2` is `0` or `1`: the case split every entrywise proof needs. -/
theorem probe_fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

macro "probe_simp" : tactic =>
  `(tactic| simp (config := { decide := true }) only [mcomp, probeBasis, probeE, probeF,
      probeH, sumL, List.map_cons, List.map_nil, sumL_cons, sumL_nil])

/-- Unfold the two matrix products and the scalars, then close the `ℚ[i]` identity. -/
macro "probe_ring" : tactic => `(tactic| (probe_simp; rat_ring))

/-- `[e,f] = h`. -/
theorem probe_comm_ef (i j : Fin 2) :
    C.sub (mcomp probeBasis probeE probeF i j) (mcomp probeBasis probeF probeE i j)
      = probeH i j := by
  rcases probe_fin2_cases i with rfl | rfl <;> rcases probe_fin2_cases j with rfl | rfl <;>
    probe_ring

/-- `[h,e] = 2e`. -/
theorem probe_comm_he (i j : Fin 2) :
    C.sub (mcomp probeBasis probeH probeE i j) (mcomp probeBasis probeE probeH i j)
      = C.add (probeE i j) (probeE i j) := by
  rcases probe_fin2_cases i with rfl | rfl <;> rcases probe_fin2_cases j with rfl | rfl <;>
    probe_ring

/-- `[h,f] = -2f`. -/
theorem probe_comm_hf (i j : Fin 2) :
    C.sub (mcomp probeBasis probeH probeF i j) (mcomp probeBasis probeF probeH i j)
      = C.neg (C.add (probeF i j) (probeF i j)) := by
  rcases probe_fin2_cases i with rfl | rfl <;> rcases probe_fin2_cases j with rfl | rfl <;>
    probe_ring

/-! ## 1b. The WRONG orientations are refused at a concrete entry

`[e,f]` and `[f,e]` differ at `(0,0)` — `h`'s entry there is `1` and the
reversed order gives `-1`, so the pair of orders cannot both be `h`.  (The
`2`-valued entries are computed but not turned into disequalities: `1+1` is an
unevaluated `Rat.add`, which `decide` cannot finish, and the wrong-sign arms for
`[h,e]`, `[h,f]` are carried by the weight identity below and by
`falsify-so3.py` family F1.) -/

/-- The reversed commutator at `(0,0)` is `-1`: the two orientations give
different scalars there. -/
theorem probe_comm_fe_val :
    C.sub (mcomp probeBasis probeF probeE 0 0) (mcomp probeBasis probeE probeF 0 0)
      = C.neg C.one := by
  probe_ring

/-- ... so it is NOT `h`'s entry `(0,0)` = 1: the `[e,f]`/`[f,e]` distinction is
not vacuous.  (`decide` only here: the two sides are `-1` and `1`, so no
irreducible `Rat.mul` is left to get stuck on.) -/
theorem probe_comm_fe_ne_h :
    C.sub (mcomp probeBasis probeF probeE 0 0) (mcomp probeBasis probeE probeF 0 0)
      ≠ probeH 0 0 := by
  rw [probe_comm_fe_val]
  simp [probeH]
  decide

/-- `[h,e]` at `(0,1)` is `+2` — the sign is `[h,e] = 2e`, not `-2e`. -/
theorem probe_comm_he_entry :
    C.sub (mcomp probeBasis probeH probeE 0 1) (mcomp probeBasis probeE probeH 0 1)
      = C.add C.one C.one := by
  probe_ring


/-! ## 2. The weight identity of `sl2_rep_comm_ef` at l = 3 -/

/-- `(2l-k)(k+1) - k(2l-k+1) = 2l-2k` at `l = 3`, all seven indices. -/
theorem probe_weight_identity :
    (List.finRange 7).all
      (fun k => (2 * 3 - k) * (k + 1) - k * (2 * 3 - k + 1) == 2 * 3 - 2 * k) = true := by
  decide

/-- ... and it FAILS with `k+1` in place of `k` — the coefficient of an `E`
shifted by one, which is the wrong action this identity is here to refuse. -/
theorem probe_weight_identity_wrong_coeff :
    (List.finRange 7).any
      (fun k => (2 * 3 - k) * (k + 1) - (k + 1) * (2 * 3 - k + 1) != 2 * 3 - 2 * k) = true := by
  decide

/-! ## 3. The census -/

/-- The rung dimensions of `SymL l` for `l = 0..3`. -/
theorem probe_census :
    (List.finRange 4).map (fun l => 2 * l + 1) = [1, 3, 5, 7] := by
  decide

/-- 1+3+5+7 = 16, the census control read off the same list. -/
theorem probe_census_sum : (List.finRange 4).foldl (fun acc l => acc + (2 * l + 1)) 0 = 16 := by
  decide

/-! ## 4. The route of `sl2_irred_7` at the integer grain -/

/-- The eigenvalue of `H` on `m_k` at `l = 3`. -/
def probeWeight (k : Fin 7) : Int := 6 - 2 * (k : Int)

/-- `prod_{i != k} (w_j - w_i)`: the scalar the Lagrange projector for `k` puts on
coordinate `j`. -/
def probeLagrange (k j : Fin 7) : Int :=
  (List.finRange 7).foldr
    (fun i acc => if i == k then acc else (probeWeight j - probeWeight i) * acc) 1

/-- The same with `w_5` set equal to `w_6`: the mutation the distinctness arm needs. -/
def probeWeightBad (k : Fin 7) : Int := if k == 5 then probeWeight 6 else probeWeight k

def probeLagrangeBad (k j : Fin 7) : Int :=
  (List.finRange 7).foldr
    (fun i acc => if i == k then acc else (probeWeightBad j - probeWeightBad i) * acc) 1

/-- The seven weights are pairwise distinct — the hypothesis the projector uses. -/
theorem probe_weights_distinct :
    (List.finRange 7).all (fun k => (List.finRange 7).all
      (fun j => (j == k) || (probeWeight j != probeWeight k))) = true := by
  decide

/-- The projector's product vanishes on every coordinate other than its own. -/
theorem probe_lagrange_vanishes :
    (List.finRange 7).all (fun k => (List.finRange 7).all
      (fun j => (j == k) || (probeLagrange k j == 0))) = true := by
  decide

/-- ... and it is NONZERO on its own coordinate: the char-0 denominator is not zero. -/
theorem probe_lagrange_ne_zero :
    (List.finRange 7).all (fun k => probeLagrange k k != 0) = true := by
  decide

/-- MUTATION: with `w_5` repeated as `w_6` the denominator vanishes at some `k`, so
`probe_lagrange_ne_zero` can go RED — the distinctness arm is load-bearing. -/
theorem probe_lagrange_bad :
    (List.finRange 7).any (fun k => probeLagrangeBad k k == 0) = true := by
  decide

/-- The kill step `H - w_m` is diagonal, and its diagonal entry vanishes exactly at
`j = m`: it kills the `m`-th coordinate and no other. -/
theorem probe_kill_diagonal :
    (List.finRange 7).all (fun m => (List.finRange 7).all
      (fun j => ((probeWeight j - probeWeight m == 0) == (j == m)))) = true := by
  decide

/-! ## 5. The same arms, l-GENERAL — every `l <= 5`

`sl2_irred` is now a theorem about every `l`, so the probe's route arms are
parameterized in `l` instead of pinned at `l = 3`.  The arithmetic is `Int`
throughout: the weight `2l-2k` is NEGATIVE for `k > l`, and a `Nat` form would
truncate exactly the sign the action needs.

The list bound is `List.range 6`, i.e. `l = 0..5` (`2l+1` up to 11, the rung of
dimension 11) — small enough that `decide` evaluates it, wide enough that the
arms are about the general statement and not about one instance. -/

/-- The eigenvalue of `H` on `m_k`, exactly, for a symbolic `l`. -/
def probeWeightN (l k : Nat) : Int := 2 * (l : Int) - 2 * (k : Int)

/-- `prod_{i != k} (w_j - w_i)` — the Lagrange scalar the proof isolates with. -/
def probeLagrangeN (l k j : Nat) : Int :=
  (List.range (2 * l + 1)).foldr
    (fun i acc => if i == k then acc else (probeWeightN l j - probeWeightN l i) * acc) 1

/-- The same with `w_1` repeated as `w_2`: the l-general mutation. -/
def probeWeightNDup (l k : Nat) : Int := if k == 1 then probeWeightN l 2 else probeWeightN l k

def probeLagrangeNDup (l k j : Nat) : Int :=
  (List.range (2 * l + 1)).foldr
    (fun i acc => if i == k then acc else (probeWeightNDup l j - probeWeightNDup l i) * acc) 1

/-- The key scalar identity `(2l-k)(k+1) - k(2l-k+1) = 2l-2k`, over `Int`, for
every `l <= 5` and every index of that rung. -/
theorem probe_weight_identity_l :
    (List.range 6).all (fun l => (List.range (2 * l + 1)).all
      (fun k => (2 * (l : Int) - (k : Int)) * ((k : Int) + 1)
        - (k : Int) * (2 * (l : Int) - (k : Int) + 1)
        == 2 * (l : Int) - 2 * (k : Int))) = true := by
  decide

/-- The `2l+1` weights are pairwise distinct, for every `l <= 5`. -/
theorem probe_weights_distinct_l :
    (List.range 6).all (fun l => (List.range (2 * l + 1)).all
      (fun k => (List.range (2 * l + 1)).all
        (fun j => (j == k) || (probeWeightN l j != probeWeightN l k)))) = true := by
  decide

/-- The kill step's diagonal `w_j - w_m` vanishes exactly at `j = m`. -/
theorem probe_kill_diagonal_l :
    (List.range 6).all (fun l => (List.range (2 * l + 1)).all
      (fun m => (List.range (2 * l + 1)).all
        (fun j => ((probeWeightN l j - probeWeightN l m == 0) == (j == m))))) = true := by
  decide

/-- The Lagrange product vanishes off its own coordinate, for every `l <= 5`. -/
theorem probe_lagrange_vanishes_l :
    (List.range 6).all (fun l => (List.range (2 * l + 1)).all
      (fun k => (List.range (2 * l + 1)).all
        (fun j => (j == k) || (probeLagrangeN l k j == 0)))) = true := by
  decide

/-- ... and is NONZERO on it: the char-0 denominator, for every `l <= 5`. -/
theorem probe_lagrange_ne_zero_l :
    (List.range 6).all (fun l => (List.range (2 * l + 1)).all
      (fun k => probeLagrangeN l k k != 0)) = true := by
  decide

/-- MUTATION, l-general: with `w_1` repeated as `w_2` the denominator vanishes at
some `k` for every `l >= 1`, so the two arms above can go RED at every `l` — not
only at the `l = 3` instance the state landed first. -/
theorem probe_lagrange_dup_l :
    (List.range 6).any (fun l => (List.range (2 * l + 1)).any
      (fun k => probeLagrangeNDup l k k == 0)) = true := by
  decide

/-! ## The probe's own audit

Same net as `Audit.lean`, so a falsifier that started leaning on `sorryAx`
would fail rule 7 instead of quietly becoming evidence. -/
#print axioms probe_comm_ef
#print axioms probe_comm_he
#print axioms probe_comm_hf
#print axioms probe_comm_fe_val
#print axioms probe_comm_fe_ne_h
#print axioms probe_comm_he_entry
#print axioms probe_fin2_cases
#print axioms probe_weight_identity
#print axioms probe_weight_identity_wrong_coeff
#print axioms probe_census
#print axioms probe_census_sum
#print axioms probe_weights_distinct
#print axioms probe_lagrange_vanishes
#print axioms probe_lagrange_ne_zero
#print axioms probe_lagrange_bad
#print axioms probe_kill_diagonal
#print axioms probe_weight_identity_l
#print axioms probe_weights_distinct_l
#print axioms probe_kill_diagonal_l
#print axioms probe_lagrange_vanishes_l
#print axioms probe_lagrange_ne_zero_l
#print axioms probe_lagrange_dup_l
