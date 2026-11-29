/-
  falsify-classical.lean — the DUPLICABLE-SECTOR falsifier (W1 leg B), written
  before `Cpm/Classical.lean` and committed first.

  An INDEPENDENT control: every object below is restated under its own name
  rather than imported from the theorems it checks, so a wrong proof in
  `Cpm/Classical.lean` cannot make this file green. Each arm asserts that a
  WRONG candidate is really false, or that a RIGHT one really holds.

  1. THE HABIT CORRECTION (refutation). "The discard is the trace, one Kraus" is
     FALSE: the discard written as the single covector `⟨Ω| = Σ_c ⟨c|` is NOT
     trace-preserving — its TP matrix is the rank-one `|Ω⟩⟨Ω|`, whose entry
     `(true, false)` is `1` where the identity has `0`. The basis index is what
     the trace costs, and the honest form (the partial trace) is a control below.
  2. THE CONTRAST (refutation, cited in-tree). The DIRECT SUM's projection
     `projOps` is not TP (`proj_not_tp`), while the Kronecker pair's marginals
     are: the same word "projection", opposite verdicts, different objects.
  3. POSITIVE CONTROLS on Bool. The copy along the basis (`Σ_c |c⟩⟨c| = I`), both
     marginals `Tr₂` and `Tr₁`, and the discard as `trace_out` are all TP. A test
     that only ran arm 1 would be the habit inverted rather than corrected.
  4. THE MUTATION ARM. A copy that DROPS the basis/input index — `K_c[p,_] =
     δ_{p.1 c}δ_{p.2 c}`, a list still indexed by the basis but blind to the
     input — is refuted: its TP matrix is `2 · ones` in ℚ (`1 + 1 ≠ 1` on the
     diagonal, and `1 + 1 ≠ 0` off it). This is
     the arm that keeps arm 3 non-vacuous: the TP verdict comes from
     measure-and-prepare's input index, not from the shape of the list.
  5. NO-CLONING AT THIS GRAIN. The copy of the state COHERENT in the basis is not
     its tensor square: the entry `((true,false),(true,false))` is `0` on the
     copy side and `1` on the `ρ ↦ ρ⊗ρ` side.

  WHAT ARM 5 DOES **NOT** SAY (INTERPRETATION, stated so the probe is not read as
  more than it is): trace preservation alone does not single out
  measure-and-prepare — the single-Kraus isometry `Σ_c |c,c⟩⟨c|` is TP too. What
  the copy in `Cpm/Classical.lean` adds is the MEASUREMENT, and arm 4 is where
  that index is shown to be load-bearing.

  Run by `scripts/cpm-check.sh` rule 7 (`lake env lean`).
-/
import Cpm.Colimit

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. The habit correction: a one-Kraus discard is not a channel -/

/-- The discard `Bool → ⊤` as ONE Kraus: the all-ones covector `Σ_c ⟨c|`. -/
def probeOneKrausDiscard : Unit → Mat Unit Bool := fun _ _ _ => C.one

/-- **REFUTED: one Kraus cannot be the discard.** Its TP matrix is `|Ω⟩⟨Ω|`,
rank one, and the off-diagonal entry `(true, false)` is `1` where `matId` has
`0`. So the discard is NOT "the trace, one Kraus". -/
theorem probe_one_kraus_discard_not_tp :
    ¬ IsTP [()] [()] probeOneKrausDiscard := by
  intro h
  simp only [IsTP] at h
  have hentry := congrFun (congrFun h true) false
  revert hentry
  simp [tpSum, probeOneKrausDiscard, sumL, List.map_cons, List.map_nil,
    C.conj_one, C.mul_one, C.add_zero, matId]
  exact one_ne_zero_C

/-- **CONTROL: the basis-indexed discard IS a channel** — the in-tree
`trace_out_tp`, applied at `α = Unit` rather than re-proved. -/
theorem probe_discard_trace_out_tp : IsTP [()] bitAs (traceOutOps Unit Bool) :=
  trace_out_tp [()] bitAs (by decide) (by intro a; cases a; simp)
    bitAs_nodup bitAs_complete

/-! ## 2. The contrast: the direct sum's projection is not a channel -/

/-- **REFUTED: the coproduct's projection.** `projOps` keeps one block and drops
the other, so the dropped block's TP-matrix entry is `0` where the identity has
`1`. Cited from the tree: this probe does not re-prove it. -/
theorem probe_coproduct_projection_not_tp : ¬ IsTP bitAs [()] (projOps Bool Bool) :=
  proj_not_tp

/-! ## 3. Positive controls: measure-and-prepare and the marginals ARE channels -/

/-- The copy along the `Bool` basis, restated: `K_c[p,a] = δ_{p.1 c}δ_{p.2 c}δ_{a c}`. -/
def probeCopyOps : Bool → Mat (Bool × Bool) Bool :=
  fun c p a => C.mul (if p.1 = c then C.one else C.zero)
                  (C.mul (if p.2 = c then C.one else C.zero) (if a = c then C.one else C.zero))

/-- **CONTROL: the copy is TP** — `Σ_c |c⟩⟨c| = I` on the source. -/
theorem probe_copy_tp : IsTP bit4As bitAs probeCopyOps := by
  simp only [IsTP]
  funext a a'
  cases a <;> cases a' <;>
    simp [tpSum, probeCopyOps, bit4As, bitAs, kronElems, sumL, List.map_cons,
      List.map_nil, C.conj_one, C.conj_zero, C.mul_one, C.mul_zero,
      C.add_zero, C.zero_add, matId]

/-- The second projection, restated: `Tr₁`, one Kraus per basis element of the
factor traced out. -/
def probeMarginal2Ops : Bool → Mat Bool (Bool × Bool) :=
  fun c b p => C.mul (if p.1 = c then C.one else C.zero) (if p.2 = b then C.one else C.zero)

/-- **CONTROL: the classical pair's FIRST marginal is TP** (the partial trace). -/
theorem probe_marginal1_tp : IsTP bitAs bitAs (traceOutOps Bool Bool) :=
  trace_out_tp bitAs bitAs bitAs_nodup bitAs_complete bitAs_nodup bitAs_complete

/-- **CONTROL: the classical pair's SECOND marginal is TP** — by computation. -/
theorem probe_marginal2_tp : IsTP bitAs bitAs probeMarginal2Ops := by
  simp only [IsTP]
  funext p p'
  obtain ⟨p1, p2⟩ := p
  obtain ⟨p1', p2'⟩ := p'
  cases p1 <;> cases p2 <;> cases p1' <;> cases p2' <;>
    simp [tpSum, probeMarginal2Ops, bitAs, sumL, List.map_cons, List.map_nil,
      C.conj_one, C.conj_zero, C.mul_one, C.mul_zero, C.zero_mul,
      C.add_zero, C.zero_add, matId]

/-! ## 4. The mutation arm: a copy that drops the basis/input index -/

/-- **REFUTED: the copy with its input index dropped.** Keep the basis index `c`
and the outcome pair, but make the Kraus op blind to the input: `K_c[p,_] =
δ_{p.1 c}δ_{p.2 c}`. Its TP matrix is `2 · ones` — one `p` per `c`, two basis
elements — so the diagonal entry is `1 + 1` where the identity has `1` (and the
off-diagonal entries are `1 + 1` where it has `0`). This is
what makes arm 3 non-vacuous: the TP verdict is spent by the input index. -/
theorem probe_copy_no_input_not_tp :
    ¬ IsTP bit4As bitAs
        (fun (c : Bool) (p : Bool × Bool) (_ : Bool) =>
          C.mul (if p.1 = c then C.one else C.zero) (if p.2 = c then C.one else C.zero)) := by
  intro h
  simp only [IsTP] at h
  have hentry := congrFun (congrFun h true) true
  revert hentry
  simp [tpSum, bit4As, bitAs, kronElems, sumL, List.map_cons, List.map_nil,
    C.conj_one, C.conj_zero, C.mul_one, C.mul_zero,
    C.add_zero, C.zero_add, matId]
  exact one_add_one_ne_one

/-! ## 5. No-cloning at this grain: the copy is not the tensor square -/

/-- The all-ones matrix — the state coherent in the `Bool` basis. -/
def probeOnes : Mat Bool Bool := fun _ _ => C.one

/-- **REFUTED: the copy IS the tensor diagonal.** `Δ(ones)` and `ones ⊗ ones`
differ at the entry `((true,false),(true,false))`: `0` versus `1`. A measure-and-
prepare never emits an off-diagonal pair; `ρ ↦ ρ ⊗ ρ` does. -/
theorem probe_copy_ne_tensor_square :
    chanApply bitAs bitAs probeCopyOps probeOnes ≠ kron probeOnes probeOnes := by
  intro h
  have h1 := congrFun (congrFun h (true, false)) (true, false)
  revert h1
  simp [chanApply, kSandwich, probeOnes, kron, probeCopyOps, bitAs, msuml,
    mcomp, dagger, sumL, List.map_cons, List.map_nil,
    sumL_cons, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero,
    C.zero_mul, C.add_zero]
  exact fun h => one_ne_zero_C h.symm
