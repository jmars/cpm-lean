/-
  falsify-exponential.lean — the LINEAR-ARROW (Choi hom-object) falsifier, written
  BEFORE `Cpm/Exponential.lean` and committed first.

  The shapes below are copied from the plan's leg-A items (handoff-cpm-w1-plan),
  not imported, because this probe is committed before that file exists — the
  `falsify-colimit.lean` pattern. Each theorem asserts that a candidate is really
  false (or really true) on concrete data, so the construction in
  `Cpm/Exponential.lean` cannot quietly assume the answer it wants.

  THE TWO PRIMARY ARMS (the negatives W1 measured — the wall):

  - `probe_eval_not_tp`: the evaluation `ev : (B⊗A)⊗A → B` is NOT a channel. Its
    Kraus is `I_B ⊗ ⟨Ω|`; the TP entry at `((true,true),false)` is `C.zero` where
    the identity there is `C.one`. So the Choi object carries the channels as
    POINTS but has no channel-level evaluation: the exponential is not internal to
    the channel category, it is an object of it.
  - `probe_currying_not_tp`: currying a TP channel does not produce a TP channel.
    The curried TP matrix of the TP channel `idK : ⊤⊗Bool → Bool` is
    `C.one + C.one` on `⊤` — the domain dimension, `d_β` — not the identity. This
    is closed with the lane's own `one_add_one_ne_one`, and it is the mechanism the
    negative rests on: the failure is the `d_β` NORMALISATION, not a refusal of
    the discard.

  THE POSITIVE CONTROLS (the things that must NOT be refused):

  - `probe_eval_computes`: `ev(choi id ⊗ ρ) = ρ` for an ARBITRARY `ρ` — the
    evaluation COMPUTES the right map. Without this half the negative above would
    be refutable by "your evaluation was wrong" rather than "the object is not
    internal".
  - `probe_choi_point_psd`: the Kraus → Choi point map has a PSD image at Bool
    (`kraus_choi_form`, the lane's one-way Choi correspondence) — the object is
    inhabited by channels, it is not an empty carrier.

  THE MUTATION ARM (why neither arm above is vacuous):

  - `probe_idRow_tp` + `probe_idRow_not_computes`: an identity-shaped candidate
    (the Kraus list indexed by the SOURCE basis, each op one row of the identity)
    IS trace-preserving — and it computes the wrong matrix (`2` in the `(true,true)`
    entry of `ρ = ones`, by counting the basis elements whose Choi diagonal is
    nonzero). So TP does not imply "computes", and computing does not imply TP:
    the two arms are independent and each has teeth against its own mutation.

  Run by `scripts/cpm-check.sh` rule 7 (`lake env lean`).
-/
import Cpm.Tower

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Scalars -/

/-- `0 ≠ 1` in ℚ — the arithmetic the evaluation negative needs. -/
theorem probe_zero_ne_one_C : C.zero ≠ C.one := by
  intro h
  have hre : (0 : Rat) = 1 := congrArg C.re h
  exact absurd hre (by decide)

/-! ## 1. The evaluation and its negative (primary arm) -/

/-- The evaluation's single Kraus: `K[b,((b',a1),a2)] = δ_{bb'}·δ_{a1 a2}`
(the Bell/co-state `⟨Ω|` on the two `A` copies, tensored with `I_B`). -/
def evalOps : Unit → Mat Bool ((Bool × Bool) × Bool) :=
  fun _ b p => C.mul (if b = p.1.1 then C.one else C.zero)
                    (if p.1.2 = p.2 then C.one else C.zero)

/-- The basis of the evaluation's source `(B ⊗ A) ⊗ A`, row-major. -/
def bit8As : List ((Bool × Bool) × Bool) := kronElems (kronElems bitAs bitAs) bitAs

theorem probe_eval_tp_entry :
    tpSum bitAs [()] evalOps ((true, true), false) ((true, true), false) = C.zero := by
  simp [tpSum, evalOps, bitAs, sumL, List.map_cons, List.map_nil,
    C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul,
    C.add_zero, C.zero_add]

/-- **MEASURED: the evaluation is NOT a channel.** On the `a1 ≠ a2` subspace its
TP matrix is `0` where the identity is `1` — the projector on `a1 = a2`, not `I`. -/
theorem probe_eval_not_tp : ¬ IsTP bitAs [()] evalOps := by
  intro h
  have h1 : tpSum bitAs [()] evalOps ((true, true), false) ((true, true), false) = C.one := by
    rw [h]; simp [matId]
  rw [probe_eval_tp_entry] at h1
  exact probe_zero_ne_one_C h1

/-! ## 2. The evaluation computes (positive control) -/

/-- **MEASURED: the evaluation COMPUTES at the CP grain.** `eval(choi id, ρ) = ρ`
for an ARBITRARY `ρ` — so the carrier's points are the channels and the evaluation
is the RIGHT map; only its normalisation fails. -/
theorem probe_eval_computes (ρ : Mat Bool Bool) :
    chanApply bit8As [()] evalOps (kron (choi [()] (idOps Bool)) ρ) = ρ := by
  funext b b'
  cases b <;> cases b' <;>
    simp [chanApply, kSandwich, evalOps, bit8As, bitAs, kronElems, kron, choi, idOps, matId,
      msuml, mcomp, dagger, sumL, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
      List.flatMap_cons, List.flatMap_nil,
      C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add]

/-- The Choi object is inhabited by channels: the Kraus → Choi point map has a PSD
image (`kraus_choi_form`, cited not re-proved). -/
theorem probe_choi_point_psd : IsSumSq bitAs (choi bitAs dephaseOps) :=
  kraus_choi_form bitAs dephaseOps

/-! ## 3. Currying and its negative (primary arm) -/

/-- A sum over a product enumeration is a sum of sums, for the currying twist. -/
theorem probe_sumL_kronElems {α γ : Type} (αs : List α) (γs : List γ) (h : α → γ → C) :
    sumL ((kronElems αs γs).map (fun p => h p.1 p.2))
      = sumL (αs.map (fun a => sumL (γs.map (h a)))) := by
  rw [kronElems, sumL_map_flatMap]
  exact sumL_map_congr (fun a _ => by rw [List.map_map]; rfl)

/-- Currying a Kraus list: the output factor moves into the source index. -/
def curryingOps {κ α β γ : Type} (K : κ → Mat γ (α × β)) : κ → Mat (γ × β) α :=
  fun i p a => K i p.1 (a, p.2)

/-- The curried map's TP matrix is the partial trace (over the output factor) of
the original's — the twist stated as an equation. -/
theorem probe_currying_tp_matrix {κ α β γ : Type} (βs : List β) (γs : List γ) (κs : List κ)
    (K : κ → Mat γ (α × β)) (a a' : α) :
    tpSum (kronElems γs βs) κs (curryingOps K) a a'
      = sumL (βs.map (fun b => tpSum γs κs K (a, b) (a', b))) := by
  simp only [tpSum, curryingOps]
  rw [sumL_map_congr (l := κs)
    (f := fun i => sumL ((kronElems γs βs).map
      (fun p => C.mul (C.conj (K i p.1 (a, p.2))) (K i p.1 (a', p.2)))))
    (g := fun i => sumL (γs.map (fun c => sumL (βs.map
      (fun b => C.mul (C.conj (K i c (a, b))) (K i c (a', b)))))))
    (fun i _ => probe_sumL_kronElems γs βs (fun c b => C.mul (C.conj (K i c (a, b))) (K i c (a', b))))]
  rw [sumL_comm κs γs (fun i c => sumL (βs.map
    (fun b => C.mul (C.conj (K i c (a, b))) (K i c (a', b)))))]
  rw [sumL_map_congr (l := γs)
    (f := fun c => sumL (κs.map (fun i => sumL (βs.map
      (fun b => C.mul (C.conj (K i c (a, b))) (K i c (a', b)))))))
    (g := fun c => sumL (βs.map (fun b => sumL (κs.map
      (fun i => C.mul (C.conj (K i c (a, b))) (K i c (a', b)))))))
    (fun c _ => sumL_comm κs βs (fun i b => C.mul (C.conj (K i c (a, b))) (K i c (a', b))))]
  rw [sumL_comm γs βs (fun c b => sumL (κs.map
    (fun i => C.mul (C.conj (K i c (a, b))) (K i c (a', b)))))]
  rw [sumL_map_congr (l := βs)
    (f := fun b => sumL (γs.map (fun c => sumL (κs.map
      (fun i => C.mul (C.conj (K i c (a, b))) (K i c (a', b)))))))
    (g := fun b => sumL (κs.map (fun i => sumL (γs.map
      (fun c => C.mul (C.conj (K i c (a, b))) (K i c (a', b)))))))
    (fun b _ => sumL_comm γs κs (fun c i => C.mul (C.conj (K i c (a, b))) (K i c (a', b))))]

/-- A TP channel `⊤ ⊗ Bool → Bool` (the identity on the second factor, single
Kraus): its currying's TP matrix should be the identity on `⊤` if currying
preserved the channel class. -/
def idK : Unit → Mat Bool (Unit × Bool) :=
  fun _ b p => if p.2 = b then C.one else C.zero

theorem probe_idK_tp : IsTP bitAs [()] idK := by
  simp only [IsTP]
  funext a a'
  obtain ⟨u, b⟩ := a
  obtain ⟨u', b'⟩ := a'
  cases u; cases u'; cases b <;> cases b' <;>
    simp [tpSum, idK, bitAs, matId, sumL, List.map_cons, List.map_nil,
      C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul,
      C.add_zero, C.zero_add]

/-- **MEASURED: currying does NOT carry TP to TP.** The curried map of a TP
channel has TP matrix `1 + 1` on `⊤` — the domain dimension, exactly. So there is
no bijection `Chan(A⊗B,C) ≅ Chan(A,C⊗B)`: the exponential does not exist in the
channel category. -/
theorem probe_currying_not_tp : ¬ IsTP (kronElems bitAs bitAs) [()] (curryingOps idK) := by
  intro h
  have h1 : tpSum (kronElems bitAs bitAs) [()] (curryingOps idK) () () = C.one := by
    rw [h]; simp [matId]
  have h2 : tpSum (kronElems bitAs bitAs) [()] (curryingOps idK) () ()
      = C.add C.one C.one := by
    simp [tpSum, curryingOps, idK, bitAs, kronElems, sumL, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, C.conj_one, C.conj_zero, C.mul_one, C.one_mul,
      C.mul_zero, C.zero_mul, C.add_zero, C.zero_add]
  rw [h2] at h1
  exact one_add_one_ne_one h1

/-! ## 4. The mutation arm: TP-but-wrong is refuted by the computation arm -/

/-- The all-ones matrix: the state the mutation arm is evaluated on. -/
def onesMat : Mat Bool Bool := fun _ _ => C.one

/-- The identity-shaped candidate: the Kraus list indexed by the SOURCE basis,
each op a single row of the identity. It IS trace-preserving — and it is the
wrong evaluation. -/
def idRowOps : ((Bool × Bool) × Bool) → Mat Bool ((Bool × Bool) × Bool) :=
  fun p b q => if q = p then (if b = p.1.1 then C.one else C.zero) else C.zero

/-- **The mutation passes the TP arm** — so the TP arm alone cannot tell a
channel-level evaluation from a wrong one. -/
theorem probe_idRow_tp : IsTP bitAs bit8As idRowOps := by
  simp only [IsTP]
  funext p q
  obtain ⟨⟨b, a1⟩, a2⟩ := p
  obtain ⟨⟨b', a1'⟩, a2'⟩ := q
  cases b <;> cases a1 <;> cases a2 <;> cases b' <;> cases a1' <;> cases a2' <;>
    simp [tpSum, idRowOps, bit8As, bitAs, kronElems, matId, sumL, List.map_cons, List.map_nil,
      sumL_cons, sumL_nil, List.flatMap_cons, List.flatMap_nil,
      C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul,
      C.add_zero, C.zero_add]

/-- **... and the computation arm refutes it**: on `ρ = ones` its `(true,true)`
entry is `1 + 1` where `ρ`'s is `1`. So `probe_eval_computes` is not vacuous — it
really rules out a TP candidate. -/
theorem probe_idRow_not_computes :
    chanApply bit8As bit8As idRowOps (kron (choi [()] (idOps Bool)) onesMat) ≠ onesMat := by
  intro h
  have hentry := congrFun (congrFun h true) true
  simp [onesMat, chanApply, kSandwich, idRowOps, bit8As, bitAs, kronElems, kron, choi,
    idOps, matId, msuml, mcomp, dagger, sumL, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
    List.flatMap_cons, List.flatMap_nil,
    C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul,
    C.add_zero, C.zero_add] at hentry
  exact one_add_one_ne_one hentry

/-! ## The probe's own audit

Same net as `Audit.lean`, so a falsifier that started leaning on `sorryAx` would
fail rule 7 instead of quietly becoming evidence. -/
#print axioms probe_zero_ne_one_C
#print axioms probe_eval_tp_entry
#print axioms probe_eval_not_tp
#print axioms probe_eval_computes
#print axioms probe_choi_point_psd
#print axioms probe_sumL_kronElems
#print axioms probe_currying_tp_matrix
#print axioms probe_idK_tp
#print axioms probe_currying_not_tp
#print axioms probe_idRow_tp
#print axioms probe_idRow_not_computes
