/-
  Cpm/Tower.lean — the concrete presheaf, the inhabited natural transformation,
  and wall 2's tower from channel-sim's `exp_dagger_tower`.

  ANTI-FIAT (PLAN.md §6 stage 3). Everything here is compiled concrete data:
  a presheaf on ω with the constant two-element object family, its restriction
  channel PROVED functorial, a natural transformation inhabited with its
  naturality PROVED, its shift verified, and the discard tower as a level
  family of channels with the wall-2 pair instantiated.

  WHICH TICK, AND WHY (a divergence from the brief, recorded in PLAN.md §6).
  The probe's tick is the normalised Hadamard `(1/√2)[[1,1],[1,-1]]`. That
  channel does not exist over ℚ(i), the field this lane is built on: `1/√2` is
  not a pair of rationals (MEASURED in `notes/probes/falsify-presheaf.py` F5),
  and the UNNORMALISED Hadamard is not a channel at all (`H†H = 2I ≠ I`, same
  probe). The tick here is therefore the dictionary's `readout`/dephasing
  channel `ρ ↦ diag ρ` (Kraus ops `|c⟩⟨c|`): TP, unital, self-adjoint and —
  the property the presheaf law needs — IDEMPOTENT. That last one is not a
  convenience: `notes/probes/falsify-presheaf.py` F1 measures that the
  restriction family `res n m = tick if n ≠ m else id` is functorial iff the
  tick is idempotent, and refutes the naive swap/Hadamard tick at
  `(n,m,k) = (0,1,2)`. A non-idempotent tick would have needed tick POWERS,
  which is a different (and weaker) story than the one wall 2 tells.

  The TOWER family is the discard (`trace_out`) family of stage 2's dictionary:
  TP at every level (`bit_trace_out_tp`, reused) and NOT unital, so its dagger
  is not TP (`prepare_not_tp`, reused) — the measured contravariance in its
  compiled form, and the reason the FORWARD guardedness square for the daggered
  family is not a square of channels at all.
-/
import Cpm.Shift
import Cpm.CPM

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The concrete basis and the tick -/

/-- The literal two-element enumeration `[true, false]` (not `List.finRange`:
core `Rat`'s operations are irreducible, so a proof by evaluation needs an index
type core can `cases` on — MEASURED in stage 1). -/
def bitAs : List Bool := [true, false]

theorem bitAs_nodup : bitAs.Nodup := by decide

theorem bitAs_complete : ∀ b : Bool, b ∈ bitAs := by intro b; cases b <;> simp [bitAs]

/-- The tensor basis `Bool ⊗ Bool`, in row-major order. -/
def bit4As : List (Bool × Bool) := kronElems bitAs bitAs

theorem bit4As_nodup : bit4As.Nodup := by decide

theorem bit4As_complete : ∀ p : Bool × Bool, p ∈ bit4As := by
  intro p
  obtain ⟨a, c⟩ := p
  cases a <;> cases c <;> simp [bit4As, bitAs, kronElems]

/-- The dictionary's `readout`/dephasing channel: Kraus ops the projectors
`|c⟩⟨c|`. TP, unital, self-adjoint and idempotent. -/
def dephaseOps : Bool → Mat Bool Bool :=
  fun c a a' => C.mul (if a = c then C.one else C.zero) (if a' = c then C.one else C.zero)

/-- The identity channel, presented with the same Kraus index as the tick (the
second op is the zero map) — so that `res` can choose between them. -/
def idBitOps : Bool → Mat Bool Bool :=
  fun c => if c = true then matId Bool else fun _ _ => C.zero

/-- The concrete-entry simp set: 0/1 entries only, no rational arithmetic. -/
macro "csimp" : tactic =>
  `(tactic| simp [bitAs, bit4As, dephaseOps, idBitOps, chanApply, msuml, kSandwich, mcomp,
      dagger, matId, sumL, tpSum, kronElems, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
      List.flatMap_cons, List.flatMap_nil, conj_delta, mul_delta,
      C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul,
      C.add_zero, C.zero_add])

/-! ## The tick's laws -/

/-- **The tick is a channel** — the presheaf is CPM-valued, not matrix-valued. -/
theorem dephase_tp : IsTP bitAs bitAs dephaseOps := by
  simp only [IsTP]
  funext a a'
  cases a <;> cases a' <;> csimp

/-- **The identity presentation is a channel.** -/
theorem idBitOps_tp : IsTP bitAs bitAs idBitOps := by
  simp only [IsTP]
  funext a a'
  cases a <;> cases a' <;> csimp

/-- **The tick is self-adjoint** — its dagger is itself, so the daggered
presheaf's tick needs no new data. -/
theorem dephase_dagger (c : Bool) : dagger (dephaseOps c) = dephaseOps c := by
  funext a a'
  cases a <;> cases a' <;> cases c <;> csimp

/-- **The tick is IDEMPOTENT** — `Φ ∘ Φ = Φ`. This is the property the
restriction family needs (`res n m = tick if n ≠ m else id`), and the one a
non-idempotent tick (the swap, the Hadamard) does not have. -/
theorem dephase_idem (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs dephaseOps (chanApply bitAs bitAs dephaseOps ρ)
      = chanApply bitAs bitAs dephaseOps ρ := by
  funext a a'
  cases a <;> cases a' <;> csimp

/-- Applying the identity presentation changes nothing. -/
theorem chanApply_idBitOps (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs idBitOps ρ = ρ := by
  funext a a'
  cases a <;> cases a' <;> csimp

/-- ... and composing it before anything else changes nothing either. -/
theorem chanApply_idBitOps_comp (K : Bool → Mat Bool Bool) (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs idBitOps (chanApply bitAs bitAs K ρ)
      = chanApply bitAs bitAs K ρ := by
  funext a a'
  cases a <;> cases a' <;> csimp

/-! ## The concrete presheaf

`res n m` is the tick for a non-trivial arrow and the identity on the diagonal.
The presheaf law is therefore exactly idempotence plus the identity laws — which
is what makes the tick's choice load-bearing rather than decorative. -/

/-- The restriction family: the tick off the diagonal, the identity on it. -/
def towerRes (n m : Nat) : Bool → Mat Bool Bool := if n = m then idBitOps else dephaseOps

/-- Every restriction is a channel (CPM-valued presheaf). -/
theorem towerRes_tp (n m : Nat) : IsTP bitAs bitAs (towerRes n m) := by
  unfold towerRes
  by_cases h : n = m
  · rw [ite_eq_left h]; exact idBitOps_tp
  · rw [ite_eq_right h]; exact dephase_tp

/-- **The concrete presheaf**: the constant `Bool` object family with the
dephasing-tick restriction. -/
def towerP : Presheaf where
  obj _ := Bool
  basis _ := bitAs
  decEq _ := inferInstance
  κ := Bool
  κs := bitAs
  res := towerRes
  res_tp := towerRes_tp

theorem towerRes_self (n : Nat) : towerRes n n = idBitOps := by
  unfold towerRes
  rw [ite_eq_left rfl]

theorem towerRes_off {n m : Nat} (h : ¬ n = m) : towerRes n m = dephaseOps := by
  unfold towerRes
  rw [ite_eq_right h]

/-- The identity law of the restriction family, stated on `Mat Bool Bool` so the
`Presheaf` projections never enter the proof. -/
theorem towerRes_id (n : Nat) (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs (towerRes n n) ρ = ρ := by
  rw [towerRes_self]
  exact chanApply_idBitOps ρ

/-- The composition law of the restriction family: four cases, the `tick/tick`
one being the tick's idempotence. -/
theorem towerRes_comp (n m k : Nat) (h1 : n ≤ m) (h2 : m ≤ k) (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs (towerRes n k) ρ
      = chanApply bitAs bitAs (towerRes n m) (chanApply bitAs bitAs (towerRes m k) ρ) := by
  by_cases hnm : n = m
  · subst m
    by_cases hnk : n = k
    · subst k
      rw [towerRes_self]
      exact (chanApply_idBitOps_comp idBitOps ρ).symm
    · rw [towerRes_off hnk, towerRes_self]
      exact (chanApply_idBitOps_comp dephaseOps ρ).symm
  · by_cases hmk : m = k
    · subst k
      rw [towerRes_off hnm, towerRes_self, chanApply_idBitOps]
    · rw [towerRes_off (by omega : ¬ n = k), towerRes_off hnm, towerRes_off hmk]
      exact (dephase_idem ρ).symm

/-- **`towerP_isPresheaf`** — the concrete restriction family really is a
presheaf: the identity law is `chanApply_idBitOps`, the composition law is
`towerRes_comp` (whose `tick/tick` case is the tick's idempotence). -/
theorem towerP_isPresheaf : IsPresheaf towerP :=
  ⟨towerRes_id, towerRes_comp⟩

/-! ## The inhabited natural transformation

The constant dephasing family: every level is the tick. It is natural because
the tick commutes with itself (off the diagonal) and with the identity (on it),
and it is NOT the identity transformation — a real inhabitant of the hom-set. -/

/-- The constant dephasing family as a natural transformation `towerP ⟶ towerP`. -/
def towerNT : NatTrans towerP towerP where
  κ := Bool
  κs := bitAs
  ops _ := dephaseOps
  tp _ := dephase_tp

/-- The naturality square, stated on `Mat Bool Bool`: `Φ_n ∘ res = res ∘ Φ_m`
with `Φ` the constant tick family. -/
theorem towerNT_square (n m : Nat) (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs dephaseOps (chanApply bitAs bitAs (towerRes n m) ρ)
      = chanApply bitAs bitAs (towerRes n m) (chanApply bitAs bitAs dephaseOps ρ) := by
  by_cases h : n = m
  case pos =>
    subst m
    rw [towerRes_self]
    exact (congrArg (chanApply bitAs bitAs dephaseOps) (chanApply_idBitOps ρ)).trans
      (chanApply_idBitOps_comp dephaseOps ρ).symm
  case neg =>
    rw [towerRes_off h]

/-- **`towerNT_natural`** — the inhabited natural transformation's square holds
at every arrow. -/
theorem towerNT_natural : IsNatural towerP towerP towerNT := by
  intro n m hle ρ
  exact towerNT_square n m ρ

/-- **The shift of the inhabited transformation is natural** — `shift_naturality`
applied to the concrete instance, which is the compiled form of "the tower's
one-clause-per-tick family survives one tick". -/
theorem towerNT_shift_natural :
    IsNatural (shiftP towerP) (shiftP towerP) (shiftNT towerNT) :=
  shift_naturality towerNT_natural

/-! ## Wall 2 at the tower: the discard family and its dagger

The tower family is the dictionary's `trace_out` at every level. It is TP at
every level and NOT unital, so its dagger (`prepare(I)`) is not TP — the
delicate clause of stage 2 (`trace_out_dagger_eq_prepare_unit`) is exactly what
makes the daggered family fail to be a family of channels. -/

/-- The discard tower: `trace_out : Bool ⊗ Bool → Bool` at every level. -/
def discardFam : LevelFam (Bool × Bool) Bool Bool :=
  ⟨bitAs, fun _ c => traceOutOps Bool Bool c⟩

/-- Every level of the discard tower is a channel (stage 2's `bit_trace_out_tp`,
reused rather than re-proved). -/
theorem discardFam_tp (n : Nat) : IsTP bitAs bitAs (discardFam.ops n) :=
  bit_trace_out_tp

/-- **The tower is forward-guarded** against the identity tick pair: one tick
later's channel is the same channel, and the identity tick transports across it
(the degenerate-but-legal tick pair — the probe's `guarded(Φ, id, G)` case with
the guard constant). -/
theorem discardFam_guarded :
    GuardedForward bit4As bitAs (idOps (Bool × Bool)) (idOps Bool) discardFam.ops := by
  intro n i j
  simp only [discardFam, idOps]
  rw [id_right bit4As bit4As_nodup bit4As_complete (traceOutOps Bool Bool j)]
  rw [id_left bitAs bitAs_nodup bitAs_complete (traceOutOps Bool Bool j)]

/-- **The transposed square holds for the daggered tower** — `guarded_dagger_contravariant`
instantiated: the dagger of the guarded discard family is guarded in the
transposed orientation, with the tick pair travelling daggered. -/
theorem discardFam_transposed :
    GuardedTransposed bit4As bitAs (idOps (Bool × Bool)) (idOps Bool)
      (fun n j => dagger (discardFam.ops n j)) :=
  guarded_dagger_contravariant bit4As bitAs (idOps (Bool × Bool)) (idOps Bool)
    discardFam.ops discardFam_guarded

/-- **... and NO daggered level is a channel**: the daggered discard's TP sum is
`2|0⟩⟨0|`, not the identity. This is stage 2's `prepare_not_tp`, reused — the
delicate clause is what makes the forward square for the daggered family
unstatable rather than merely unproved.

QUANTIFIER, STATED EXACTLY: the compiled statement is about LEVEL 0 only
(`discardFam.ops 0`), and so is `wall2_tower`'s conjunct (d). That is sound for
every level ONLY because `discardFam.ops` is constant in `n`
(`Tower.lean`'s `fun _ c => traceOutOps Bool Bool c`), so level 0 IS every
level definitionally. If the tower's ops ever become `n`-dependent this must be
widened to `∀ n, ¬ IsTP … (discardFam.ops n)` — the docstring must not claim
more than the compiled quantifier. -/
theorem discardFam_dagger_not_tp :
    ¬ IsTP bit4As bitAs (fun j => dagger (discardFam.ops 0 j)) :=
  prepare_not_tp

/-- **`wall2_tower`** — WALL 2 as a theorem pair, at the concrete tower:

(a) every level of the discard tower is a CHANNEL;
(b) the dagger commutes with the shift pointwise, `(▷Φ)† = ▷(Φ†)` (the 8/8);
(c) the daggered family is guarded in the TRANSPOSED orientation;
(d) NO daggered level is a channel — compiled at LEVEL 0 (conjunct (d) below
    is `discardFam.ops 0`); sound for every level because the ops are constant
    in `n`, and stated with that quantifier rather than overclaimed. So the
    forward orientation is not a square of channels at all, and "fixing" the
    variance by fiat is refuted by compiled data rather than by a comment.

The pair is (b)+(c) versus (d): the pointwise commutation holds, the square
does not survive in the same form. That is CRACKED in channel-sim's sense,
stated as a theorem instead of a verdict. -/
theorem wall2_tower :
    (∀ n : Nat, IsTP bitAs bitAs (discardFam.ops n))
      ∧ (∀ (n : Nat) (j : Bool),
          (discardFam.shift).dagger.ops n j = (discardFam.dagger).shift.ops n j)
      ∧ GuardedTransposed bit4As bitAs (idOps (Bool × Bool)) (idOps Bool)
          (fun n j => dagger (discardFam.ops n j))
      ∧ ¬ IsTP bit4As bitAs (fun j => dagger (discardFam.ops 0 j)) :=
  ⟨discardFam_tp, fun n j => dagger_shift_commutes discardFam n j,
    discardFam_transposed, discardFam_dagger_not_tp⟩
