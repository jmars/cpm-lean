/-
  Cpm/Exponential.lean — THE LINEAR ARROW: the Choi hom-OBJECT, and the two
  measured negatives that keep CPM from being monoidal closed.

  THE CLAIM THIS FILE CARRIES, exactly:

  * The object of channels `A → B` EXISTS. It is the Choi carrier `β × α`
    (`homCarrier`), and every channel has a point on it (`homPoint`), whose image
    is a sum of Hermitian squares by the lane's `kraus_choi_form` — cited, not
    re-proved. This is an OBJECT of the lane's category, not an internal hom: a
    channel is a Kraus LIST here, so CP-ness is by construction and CP-currying is
    a bijection of CP maps at the set level (the two-way Choi correspondence over ℂ
    is the companion's `choi_psd_iff_kraus_ℂ`, not this file).
  * The evaluation is the RIGHT map and NOT a channel: `eval_computes` proves
    `ev(choi id ⊗ ρ) = ρ` for an ARBITRARY `ρ` AT THE `Bool` WITNESS (`α = β =
    Bool`, basis `bit8As`; the general-basis lift of `eval_computes` is NOT
    proved in this file), while `eval_not_tp` proves its TP matrix is the
    projector on the `a1 = a2` subspace — `C.zero` where the identity is `C.one`
    — and `eval_not_tp_general` lifts THAT verdict to arbitrary index types
    (with a mismatch witness `p.1.2 ≠ p.2`; unit B3's one landed lift).
  * Currying does NOT carry TP to TP. The curried map's TP matrix is the partial
    trace of the original's over the output factor (`currying_tp_matrix`), which at
    `⊤ ⊗ Bool → Bool` is `1 + 1 = d_β`, not the identity (`currying_not_tp`, closed
    with the lane's `one_add_one_ne_one`). The failure is the `d_β` NORMALISATION,
    not a refusal of the discard, so no kernel relaxation removes it.
  * Cartesian closure of CPM is separately FALSE and proved in-tree
    (`cpm_coproducts_not_products`, Cpm/Colimit.lean).

  So W1 closes for the care calculus's LINEAR ARROW as: the arrow TYPE denotes an
  object (the Choi carrier), and trace-preservation is a property of the TERM, not
  of the type. There is no channel-level exponential — no β/η at the channel
  grain. Nothing here interprets a derivation: this is an object and two
  refutations, not a semantics.

  The two negatives were measured first, in the plan's /tmp spikes (a.lean,
  c.lean), and are committed ahead of this file as `notes/probes/falsify-
  exponential.lean` (gate rule 7 compiles it).
-/
import Cpm.Tower

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The hom-object: the Choi carrier, inhabited by channels -/

/-- **The object of channels `A → B`**: the Choi carrier `β × α` (rows target,
columns source, the lane's convention). This is a `Type`, hence an object of the
lane's category — the arrow's denotation, with no β on it. -/
abbrev homCarrier (α β : Type) : Type := Mat (β × α) (β × α)

/-- A channel's point on the hom-object: its Choi matrix. -/
def homPoint {κ α β : Type} (κs : List κ) (K : κ → Mat β α) : homCarrier α β :=
  choi κs K

/-- **The point is ON the object**: the Kraus → Choi image is a sum of Hermitian
squares — `kraus_choi_form` cited from `Cpm/Choi.lean`, not re-proved. -/
theorem homPoint_isSumSq {κ α β : Type} (κs : List κ) (K : κ → Mat β α) :
    IsSumSq κs (homPoint κs K) :=
  kraus_choi_form κs K

/-! ## The evaluation, and its measured negative

`ev : (B ⊗ A) ⊗ A → B` is the single Kraus `I_B ⊗ ⟨Ω|`: the co-state pairs the
two `A` copies. It computes correctly and it is not a channel. -/

/-- The evaluation's single Kraus: `K[b,((b',a1),a2)] = δ_{bb'}·δ_{a1 a2}`. -/
def evalOps {α β : Type} [DecidableEq α] [DecidableEq β] :
    Unit → Mat β ((β × α) × α) :=
  fun _ b p => C.mul (if b = p.1.1 then C.one else C.zero)
                    (if p.1.2 = p.2 then C.one else C.zero)

/-- The basis of the evaluation's source `(B ⊗ A) ⊗ A`, at the `Bool` witness. -/
def bit8As : List ((Bool × Bool) × Bool) := kronElems (kronElems bitAs bitAs) bitAs

/-- **MEASURED: the evaluation COMPUTES.** `ev(choi id ⊗ ρ) = ρ` entrywise for an
ARBITRARY `ρ`: the carrier's points really are the channels, and the evaluation is
the right map. Only its normalisation fails (below). -/
theorem eval_computes (ρ : Mat Bool Bool) :
    chanApply bit8As [()] (evalOps (α := Bool) (β := Bool)) (kron (choi [()] (idOps Bool)) ρ) = ρ := by
  funext b b'
  cases b <;> cases b' <;>
    simp [chanApply, kSandwich, evalOps, bit8As, bitAs, kronElems, kron, choi, idOps, matId,
      msuml, mcomp, dagger, sumL, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
      List.flatMap_cons, List.flatMap_nil,
      C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add]

/-- `0 ≠ 1` in ℚ — the arithmetic the two negatives are closed with. -/
theorem zero_ne_one_C : C.zero ≠ C.one := by
  intro h
  have hre : (0 : Rat) = 1 := congrArg C.re h
  exact absurd hre (by decide)

/-- The evaluation's TP entry on the `a1 ≠ a2` subspace: `C.zero`. -/
theorem eval_tp_entry :
    tpSum bitAs [()] (evalOps (α := Bool) (β := Bool)) ((true, true), false) ((true, true), false) = C.zero := by
  simp [tpSum, evalOps, bitAs, sumL, List.map_cons, List.map_nil,
    C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul,
    C.add_zero, C.zero_add]

/-- **MEASURED: the evaluation is NOT a channel.** Its TP matrix is the projector
on the `a1 = a2` subspace: at `((true,true),false)` it is `C.zero` where `matId` is
`C.one`. So the object exists but carries no channel-level evaluation — the arrow
is not a monoidal exponential. -/
theorem eval_not_tp : ¬ IsTP bitAs [()] (evalOps (α := Bool) (β := Bool)) := by
  intro h
  have h1 : tpSum bitAs [()] (evalOps (α := Bool) (β := Bool)) ((true, true), false) ((true, true), false) = C.one := by
    rw [h]; simp [matId]
  rw [eval_tp_entry] at h1
  exact zero_ne_one_C h1

/-- **The arbitrary-basis lift of `eval_not_tp`** (PLAN.md W1 leg B, unit B3).
For ANY index types and ANY target enumeration `βs`, a source point `p` with
`p.1.2 ≠ p.2` has TP entry `C.zero` — the co-state pairs the two `A` copies, so
the mismatched pair dies — while `matId` has `C.one` there. The witness
hypothesis is exactly what the `Bool` instance supplies by computation
(`((true,true),false)`), and the proof is the same premise without the case
split: the mismatch zeroes every term of the sum for any basis list. The other
two A1 witnesses (`eval_computes`, `currying_not_tp`) are NOT lifted here — the
computation is a nested `kronElems`/`sumL` reshape and a `d_β` non-negativity
argument respectively, priced in the unit's report rather than guessed at. -/
theorem eval_not_tp_general {α β : Type} [DecidableEq α] [DecidableEq β]
    (βs : List β) (p : (β × α) × α) (h : p.1.2 ≠ p.2) :
    ¬ IsTP βs [()] (evalOps (α := α) (β := β)) := by
  intro htp
  have hentry := congrFun (congrFun htp p) p
  have hzero : tpSum βs [()] (evalOps (α := α) (β := β)) p p = C.zero := by
    simp only [tpSum, evalOps, List.map_cons, List.map_nil, sumL_cons, h,
      ite_false, C.mul_zero, C.add_zero, C.zero_add, sumL]
    exact sumL_map_eq_zero βs _ (fun _ _ => rfl)
  have hone : matId ((β × α) × α) p p = C.one := by simp [matId]
  rw [hzero, hone] at hentry
  exact zero_ne_one_C hentry

/-! ## Currying, and its measured negative

Currying moves the output factor of a Kraus map into the source index. Its TP
matrix is the partial trace over that factor — the `d_β` that no channel-level
currying can hide. -/

/-- A sum over a product enumeration is a sum of sums (`sumL_map_flatMap`, read
for the double index the currying twist needs). -/
theorem sumL_kronElems {α γ : Type} (αs : List α) (γs : List γ) (h : α → γ → C) :
    sumL ((kronElems αs γs).map (fun p => h p.1 p.2))
      = sumL (αs.map (fun a => sumL (γs.map (h a)))) := by
  rw [kronElems, sumL_map_flatMap]
  exact sumL_map_congr (fun a _ => by rw [List.map_map]; rfl)

/-- Currying a Kraus list: `L_i[(c,b),a] = K_i[c,(a,b)]`. -/
def curryingOps {κ α β γ : Type} (K : κ → Mat γ (α × β)) : κ → Mat (γ × β) α :=
  fun i p a => K i p.1 (a, p.2)

/-- **THE TWIST AS AN EQUATION**: the curried map's TP matrix is the partial trace
of the original's over the output factor — `partial_trace` (Cpm/Choi.lean) read
through the reshuffle. -/
theorem currying_tp_matrix {κ α β γ : Type} (βs : List β) (γs : List γ) (κs : List κ)
    (K : κ → Mat γ (α × β)) (a a' : α) :
    tpSum (kronElems γs βs) κs (curryingOps K) a a'
      = sumL (βs.map (fun b => tpSum γs κs K (a, b) (a', b))) := by
  simp only [tpSum, curryingOps]
  rw [sumL_map_congr (l := κs)
    (f := fun i => sumL ((kronElems γs βs).map
      (fun p => C.mul (C.conj (K i p.1 (a, p.2))) (K i p.1 (a', p.2)))))
    (g := fun i => sumL (γs.map (fun c => sumL (βs.map
      (fun b => C.mul (C.conj (K i c (a, b))) (K i c (a', b)))))))
    (fun i _ => sumL_kronElems γs βs
      (fun c b => C.mul (C.conj (K i c (a, b))) (K i c (a', b))))]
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
    (fun b _ => sumL_comm γs κs
      (fun c i => C.mul (C.conj (K i c (a, b))) (K i c (a', b))))]

/-- The TP channel `⊤ ⊗ Bool → Bool` (the identity on the second factor, one
Kraus): if currying preserved the channel class, its curried TP matrix would be
the identity on `⊤`. -/
def idK : Unit → Mat Bool (Unit × Bool) :=
  fun _ b p => if p.2 = b then C.one else C.zero

theorem idK_tp : IsTP bitAs [()] idK := by
  simp only [IsTP]
  funext a a'
  obtain ⟨u, b⟩ := a
  obtain ⟨u', b'⟩ := a'
  cases u; cases u'; cases b <;> cases b' <;>
    simp [tpSum, idK, bitAs, matId, sumL, List.map_cons, List.map_nil,
      C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul,
      C.add_zero, C.zero_add]

/-- **MEASURED: currying does NOT carry TP to TP.** A TP channel curries to a TP
matrix of `1 + 1 = d_β` on `⊤` — the domain dimension, exactly. So there is no
bijection `Chan(A⊗B,C) ≅ Chan(A,C⊗B)`: the channel category has no exponential,
and the failure is the `d_β` normalisation, not the discard. -/
theorem currying_not_tp : ¬ IsTP (kronElems bitAs bitAs) [()] (curryingOps idK) := by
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
