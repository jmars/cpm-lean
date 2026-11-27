/-
  falsify-colimit.lean — the COLIMITS falsifier (U1+U2 of the colimits unit),
  written BEFORE `Cpm/Colimit.lean` and committed first.

  What it FALSIFIES — each theorem below asserts that a WRONG candidate is
  really false, on concrete data, so the construction cannot quietly assume the
  right answer:

  - `probe_off_diagonal_not_tp`: a block op with a NONZERO off-diagonal block is
    NOT a channel. The direct sum (the finite coproduct of CPM) needs its
    off-diagonal blocks ZERO; a block matrix that is merely CP is not the
    coproduct's injection.
  - `probe_weak_step_ok_not_natural`: the one-step cocone square weakened to the
    DIAGONAL only (`n = m`) does NOT force naturality. The reset presheaf with
    dephasing legs satisfies the diagonal square at every level and is not
    natural at `0 ≤ 1`. So the factoring theorem genuinely needs the square at
    every `n`, not just on the diagonal.
  - `probe_uniqueness_needs_every_level`: two DIFFERENT natural transformations
    that agree with the colimit's legs at level 0 and differ at level 1. The
    uniqueness arm has to compare two distinct arrows and has to use EVERY
    level — a proof that compared a quantity with itself, or that only checked
    level 0, would be green and vacuous (the w293 F6 lesson).

  Positive controls (the things that must NOT be refused): the correct one-step
  square holds for the colimit's own identity legs, and the block op with zero
  off-diagonal blocks is TP.

  MEASURED in /tmp, not reproducible here because a mutation that does not
  typecheck cannot be committed: (a) weakening `step_ok` to `n = m` makes
  `cocone_factors` RED — its proof reads the square at `n + k`; (b) putting the
  chain map OUTSIDE the leg (`step ∘ φₙ = φₙ₊₁ ∘ res`) does not typecheck
  against `cocone_gap`'s goal. The orientation is forced by the statement.

  NOT REBUILT, cited: the non-idempotent-swap-tick refutation is
  `notes/probes/falsify-fixpoint.py` F5 (`swap² = id ≠ swap`, so the chain's
  `hidem` is not free). The colimit's `hidem` hypothesis is that same fact, so
  this file cites it instead of re-deriving it.

  Run by `scripts/cpm-check.sh` rule 7 (`lake env lean`).
-/
import Cpm.Fixpoint

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. The direct sum's block ops, and the off-diagonal zero

The shapes here are the ones `Cpm/Colimit.lean` builds; they are copied rather
than imported because this probe is committed FIRST, before that file exists. -/

/-- The left block of a direct sum: `K` on the `inl` block, zero elsewhere. -/
def blkL {κ α β : Type} (K : κ → Mat α α) (i : κ) : Mat (α ⊕ β) (α ⊕ β) :=
  fun p q => match p, q with
    | Sum.inl a, Sum.inl a' => K i a a'
    | _, _ => C.zero

/-- The right block of a direct sum. -/
def blkR {μ α β : Type} (L : μ → Mat β β) (j : μ) : Mat (α ⊕ β) (α ⊕ β) :=
  fun p q => match p, q with
    | Sum.inr b, Sum.inr b' => L j b b'
    | _, _ => C.zero

/-- The direct sum of two Kraus lists, indexed by `κ ⊕ μ`. -/
def blockOps {κ μ α β : Type} (K : κ → Mat α α) (L : μ → Mat β β) :
    (κ ⊕ μ) → Mat (α ⊕ β) (α ⊕ β) :=
  fun s => match s with
    | Sum.inl i => blkL K i
    | Sum.inr j => blkR L j

/-- The enumeration of a direct sum, `inl` block then `inr` block. -/
def sumAs {α β : Type} (αs : List α) (βs : List β) : List (α ⊕ β) :=
  αs.map Sum.inl ++ βs.map Sum.inr

/-- A block op with a NONZERO off-diagonal block: `|inl true⟩⟨inr true|`. It is
CP (it is one Kraus op) but it is not the coproduct's injection — and it fails
TP, which is the falsifier's point. -/
def offDiagOps : Unit → Mat (Bool ⊕ Bool) (Bool ⊕ Bool) :=
  fun _ p q => match p, q with
    | Sum.inl true, Sum.inr true => C.one
    | _, _ => C.zero

/-- `reset`: the Kraus ops `|true⟩⟨c|` — the channel `ρ ↦ tr(ρ)·|true⟩⟨true|`. -/
def resetOps : Bool → Mat Bool Bool :=
  fun c a a' => if a = true then (if a' = c then C.one else C.zero) else C.zero

/-- The trace over the two-element basis. -/
def bitTr (ρ : Mat Bool Bool) : C := C.add (ρ true true) (ρ false false)

/-- The seed `|false⟩⟨false|`, the witness that separates `reset` from the
dephasing channel. -/
def falseSeed : Mat Bool Bool :=
  fun a a' => if a = false then (if a' = false then C.one else C.zero) else C.zero

/-- The reset presheaf's restriction family: identity on the diagonal, `reset`
off it. -/
def resetRes (n m : Nat) : Bool → Mat Bool Bool :=
  if n = m then idBitOps else resetOps

/-- The concrete-entry simp set: 0/1 entries only, no rational arithmetic. -/
macro "psimp" : tactic =>
  `(tactic| simp [bitAs, bitAs_nodup, bitAs_complete, dephaseOps, idBitOps, resetOps,
      blkL, blkR, blockOps, offDiagOps, sumAs, bitTr, falseSeed, resetRes,
      chanApply, msuml, kSandwich, mcomp, dagger, matId, sumL, tpSum, kronElems,
      chainRes, chainP, dephaseChain, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
      List.flatMap_cons, List.flatMap_nil, conj_delta, mul_delta,
      C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul,
      C.add_zero, C.zero_add])

/-- `0 ≠ 1` in this lane's scalars (the same fact as `Cpm/SO3.lean`'s
`C_one_ne_zero`, re-proved here because the probe imports only `Cpm.Fixpoint`). -/
theorem probe_zero_ne_one_C : C.zero ≠ C.one := by
  intro h
  have h1 : (0 : Rat) = 1 := congrArg C.re h
  have h2 : (0 : Rat) < 1 := by rw [Rat.lt_iff]; decide
  rw [h1] at h2
  exact Rat.lt_irrefl h2

/-- **A nonzero off-diagonal block is not TP.** The `(inl true, inl true)` entry
of the TP sum is `0` while the identity's is `1`: the direct sum's off-diagonal
blocks must be zero, and a merely-CP block op is refused. -/
theorem probe_off_diagonal_not_tp :
    ¬ IsTP (sumAs bitAs bitAs) [()] offDiagOps := by
  intro h
  have hentry : tpSum (sumAs bitAs bitAs) [()] offDiagOps (Sum.inl true) (Sum.inl true)
      = matId (Bool ⊕ Bool) (Sum.inl true) (Sum.inl true) :=
    congrFun (congrFun h (Sum.inl true)) (Sum.inl true)
  have hzero : tpSum (sumAs bitAs bitAs) [()] offDiagOps (Sum.inl true) (Sum.inl true)
      = C.zero := by psimp
  have hone : matId (Bool ⊕ Bool) (Sum.inl true) (Sum.inl true) = C.one := by psimp
  rw [hzero, hone] at hentry
  exact probe_zero_ne_one_C hentry

/-- **Positive control**: the block op with ZERO off-diagonal blocks IS TP — the
good candidate the falsifier must not refuse. -/
theorem probe_block_dephase_tp :
    IsTP (sumAs bitAs bitAs) (bitAs.map Sum.inl ++ bitAs.map Sum.inr)
      (blockOps dephaseOps dephaseOps) := by
  simp only [IsTP]
  funext p q
  cases p with
  | inl a =>
    cases q with
    | inl a' => cases a <;> cases a' <;> psimp
    | inr b => cases a <;> cases b <;> psimp
  | inr b =>
    cases q with
    | inl a => cases b <;> cases a <;> psimp
    | inr b' => cases b <;> cases b' <;> psimp

/-! ## 2. The reset presheaf: the diagonal cocone square is NOT enough

`reset` is a channel the lane did not have: `ρ ↦ tr(ρ)·|true⟩⟨true|`. It is TP,
idempotent, and NOT the dephasing channel — which is exactly what is needed to
separate the diagonal square from naturality. -/

/-- **The reset channel's action**: `ρ ↦ tr(ρ)·|true⟩⟨true|`. -/
theorem reset_apply (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs resetOps ρ
      = fun a a' => if a = true then (if a' = true then bitTr ρ else C.zero) else C.zero := by
  funext a a'
  cases a <;> cases a' <;> psimp

/-- **`reset` is a channel.** -/
theorem reset_tp : IsTP bitAs bitAs resetOps := by
  simp only [IsTP]
  funext a a'
  cases a <;> cases a' <;> psimp

/-- **`reset` is idempotent** — the law a presheaf's off-diagonal restrictions
need. -/
theorem reset_idem (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs resetOps (chanApply bitAs bitAs resetOps ρ)
      = chanApply bitAs bitAs resetOps ρ := by
  rw [reset_apply ρ]
  rw [reset_apply (fun a a' =>
    if a = true then (if a' = true then bitTr ρ else C.zero) else C.zero)]
  funext a a'
  cases a <;> cases a' <;> psimp

/-- **`reset` is NOT the dephasing channel** — the separation the falsifier
needs, on one matrix and one entry. -/
theorem reset_ne_dephase :
    ¬ (∀ ρ : Mat Bool Bool,
        chanApply bitAs bitAs resetOps ρ = chanApply bitAs bitAs dephaseOps ρ) := by
  intro h
  have hw := congrFun (congrFun (h falseSeed) true) true
  have hreset : chanApply bitAs bitAs resetOps falseSeed true true = C.one := by
    psimp
  have hdephase : chanApply bitAs bitAs dephaseOps falseSeed true true = C.zero := by
    psimp
  rw [hreset, hdephase] at hw
  exact probe_zero_ne_one_C hw.symm

theorem resetRes_self (n : Nat) : resetRes n n = idBitOps := by
  unfold resetRes
  rw [ite_eq_left rfl]

theorem resetRes_off {n m : Nat} (h : ¬ n = m) : resetRes n m = resetOps := by
  unfold resetRes
  rw [ite_eq_right h]

theorem resetRes_tp (n m : Nat) : IsTP bitAs bitAs (resetRes n m) := by
  by_cases h : n = m
  · subst h
    rw [resetRes_self]
    exact idBitOps_tp
  · rw [resetRes_off h]
    exact reset_tp

/-- **The reset presheaf** — a genuine presheaf on ω (so the falsifier cannot be
dismissed as "the target was not a presheaf"). -/
def resetP : Presheaf where
  obj _ := Bool
  basis _ := bitAs
  decEq _ := inferInstance
  κ := Bool
  κs := bitAs
  res := resetRes
  res_tp := resetRes_tp

/-- The composition law of the reset family: four cases, the `reset/reset` one
being `reset`'s idempotence. -/
theorem resetRes_comp (n m k : Nat) (h1 : n ≤ m) (h2 : m ≤ k) (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs (resetRes n k) ρ
      = chanApply bitAs bitAs (resetRes n m) (chanApply bitAs bitAs (resetRes m k) ρ) := by
  by_cases hnm : n = m
  · subst m
    by_cases hnk : n = k
    · subst k
      rw [resetRes_self]
      simp only [chanApply_idBitOps]
    · rw [resetRes_off hnk, resetRes_self]
      exact (chanApply_idBitOps_comp resetOps ρ).symm
  · by_cases hmk : m = k
    · subst k
      rw [resetRes_off hnm, resetRes_self, chanApply_idBitOps]
    · rw [resetRes_off (by omega : ¬ n = k), resetRes_off hnm, resetRes_off hmk]
      exact (reset_idem ρ).symm

/-- **`resetP` is a presheaf.** -/
theorem resetP_isPresheaf : IsPresheaf resetP :=
  ⟨fun n ρ => by
    show chanApply bitAs bitAs (resetRes n n) ρ = ρ
    rw [resetRes_self]
    exact chanApply_idBitOps ρ, resetRes_comp⟩

/-! ## 3. The diagonal-only cocone square does not force naturality -/

/-- A cocone whose one-step square is assumed ONLY on the diagonal (`n = m`):
the weakening this probe refuses. (The real structure's square is at every `n`,
with the chain map INSIDE the leg.) -/
structure WeakCocone (C : Chain) (Q : Presheaf) where
  /-- The Kraus index of the legs. -/
  κφ : Type
  /-- The Kraus list of the legs. -/
  φs : List κφ
  /-- The leg `C.A → Q.obj n`. -/
  ops : (n : Nat) → κφ → Mat (Q.obj n) C.A
  /-- Every leg is a channel. -/
  tp : ∀ n, @IsTP κφ C.A (Q.obj n) (Q.basis n) φs (ops n) C.decEq
  /-- The square, assumed on the DIAGONAL ONLY. -/
  diag_ok : ∀ (n : Nat) (ρ : Mat C.A C.A),
    chanApply C.basis φs (ops n) (chanApply C.basis C.κs C.step ρ)
      = chanApply (Q.basis n) Q.κs (Q.res n n) (chanApply C.basis φs (ops n) ρ)

/-- The natural transformation a weak cocone presents. -/
def weakNT (C : Chain) (Q : Presheaf) (w : WeakCocone C Q) : NatTrans (chainP C) Q where
  κ := w.κφ
  κs := w.φs
  ops n := w.ops n
  tp n := w.tp n

/-- The witness: the dephasing legs into the reset presheaf. Its diagonal square
holds — each leg kills the tick (`dephase ∘ dephase = dephase`) and the target's
diagonal restriction is the identity. -/
def dephaseLegs : WeakCocone dephaseChain resetP where
  κφ := Bool
  φs := bitAs
  ops _ := dephaseOps
  tp _ := dephase_tp
  diag_ok := by
    intro n ρ
    show chanApply bitAs bitAs dephaseOps (chanApply bitAs bitAs dephaseOps ρ)
      = chanApply bitAs bitAs (resetRes n n) (chanApply bitAs bitAs dephaseOps ρ)
    rw [resetRes_self]
    simp only [chanApply_idBitOps]
    exact dephase_idem ρ

/-- **The diagonal square is NOT enough**: the dephasing legs into the reset
presheaf satisfy it at every level and are NOT natural at `0 ≤ 1`. -/
theorem probe_weak_step_ok_not_natural :
    ¬ IsNatural (chainP dephaseChain) resetP
        (weakNT dephaseChain resetP dephaseLegs) := by
  intro h
  have h01 := h 0 1 (by omega) falseSeed
  simp only [weakNT, dephaseLegs, chainP, dephaseChain, resetP, chainRes, resetRes] at h01
  have h01' : chanApply bitAs bitAs dephaseOps (chanApply bitAs bitAs dephaseOps falseSeed)
      = chanApply bitAs bitAs resetOps (chanApply bitAs bitAs dephaseOps falseSeed) := by
    simpa only [ite_eq_right (by decide : ¬ (0 : Nat) = 1)] using h01
  have hleft : chanApply bitAs bitAs dephaseOps
      (chanApply bitAs bitAs dephaseOps falseSeed) true true = C.zero := by
    rw [dephase_idem]
    psimp
  have hright : chanApply bitAs bitAs resetOps
      (chanApply bitAs bitAs dephaseOps falseSeed) true true = C.one := by
    rw [reset_apply]
    psimp
  have hentry := congrFun (congrFun h01' true) true
  rw [hleft, hright] at hentry
  exact probe_zero_ne_one_C hentry

/-- **Positive control**: the FULL one-step square (every `n`, chain map inside
the leg) holds for the colimit's own identity legs. The orientation the real
structure states is the one that is true. -/
theorem probe_identity_legs_step_square (n : Nat) (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs idBitOps (chanApply bitAs bitAs dephaseOps ρ)
      = chanApply bitAs bitAs (chainRes dephaseChain n (n + 1))
          (chanApply bitAs bitAs idBitOps ρ) := by
  rw [chanApply_idBitOps, chainRes_off dephaseChain (by omega), chanApply_idBitOps]
  rfl

/-! ## 4. Uniqueness must compare two DIFFERENT arrows, at EVERY level -/

/-- A natural transformation agreeing with the dephasing legs at level 0 and
switching to `reset` from level 1 on. -/
def hybridNT : NatTrans (chainP dephaseChain) resetP where
  κ := Bool
  κs := bitAs
  ops n := match n with
    | 0 => dephaseOps
    | _ + 1 => resetOps
  tp n := by
    cases n with
    | zero => exact dephase_tp
    | succ k => exact reset_tp

/-- The constant dephasing family, as a natural transformation. -/
def dephaseNT : NatTrans (chainP dephaseChain) resetP where
  κ := Bool
  κs := bitAs
  ops _ := dephaseOps
  tp _ := dephase_tp

/-- The hybrid agrees with the legs at LEVEL 0 — so a uniqueness argument that
checked only level 0 (or compared an arrow with itself) would accept it. -/
theorem probe_hybrid_agrees_at_level_zero :
    ChanEq bitAs hybridNT.κs (hybridNT.ops 0) dephaseNT.κs (dephaseNT.ops 0) := by
  intro ρ
  rfl

/-- **... and it is NOT the legs' arrow**: the two differ at level 1, so the
uniqueness arm must quantify over every level and must compare two distinct
natural transformations (never a quantity with itself — the w293 F6 lesson). -/
theorem probe_uniqueness_needs_every_level :
    ¬ (∀ n : Nat, ChanEq bitAs hybridNT.κs (hybridNT.ops n) dephaseNT.κs (dephaseNT.ops n)) := by
  intro h
  have h1 := h 1 (chanApply bitAs bitAs dephaseOps falseSeed)
  have hleft : chanApply bitAs bitAs resetOps
      (chanApply bitAs bitAs dephaseOps falseSeed) true true = C.one := by
    rw [reset_apply]
    psimp
  have hright : chanApply bitAs bitAs dephaseOps
      (chanApply bitAs bitAs dephaseOps falseSeed) true true = C.zero := by
    rw [dephase_idem]
    psimp
  have hentry : chanApply bitAs bitAs resetOps
      (chanApply bitAs bitAs dephaseOps falseSeed) true true
      = chanApply bitAs bitAs dephaseOps
          (chanApply bitAs bitAs dephaseOps falseSeed) true true :=
    congrFun (congrFun h1 true) true
  rw [hleft, hright] at hentry
  exact probe_zero_ne_one_C hentry.symm

/-! ## The probe's own audit

Same net as `Audit.lean`, so a falsifier that started leaning on `sorryAx`
would fail rule 7 instead of quietly becoming evidence. -/
#print axioms probe_zero_ne_one_C
#print axioms probe_off_diagonal_not_tp
#print axioms probe_block_dephase_tp
#print axioms reset_apply
#print axioms reset_tp
#print axioms reset_idem
#print axioms reset_ne_dephase
#print axioms resetRes_tp
#print axioms resetP_isPresheaf
#print axioms probe_weak_step_ok_not_natural
#print axioms probe_identity_legs_step_square
#print axioms probe_hybrid_agrees_at_level_zero
#print axioms probe_uniqueness_needs_every_level
