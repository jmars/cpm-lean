/-
  Cpm/CPM.lean — the channel dagger, the `trace_out` / `prepare(I)` pair, and
  concrete runnable channels.

  The delicate clause wall 2 measured (paper.md:209, ledger #1232) is stated
  here as `trace_out_dagger_eq_prepare_unit`: the adjoint of tracing a factor
  out is the maximally mixed preparation on that factor, which is UNITAL and
  NOT trace-preserving. That asymmetry is why the channel fragment is not
  dagger-stable, and it is stated exactly rather than smoothed.

  Anti-fiat (PLAN.md §6): `bit_swap_tp` and `bit_trace_out_tp` are concrete
  channels with their TP conditions PROVED — the category is inhabited by
  runnable instances, not by an interface. The concrete index type is `Bool`
  (a two-element basis with the explicit enumeration `[true, false]`): core
  `Rat`'s operations are irreducible, so a proof by evaluation needs an index
  type core can `cases` on, and `Fin 2` is not one without Mathlib.
-/
import Cpm.Choi

-- `IsUnital` lives in namespace `Cpm` (it would otherwise clash at the root
-- with mathlib's `IsUnital`); this file's five uses read it unqualified.
open Cpm

/-! ## The channel dagger -/

/-- The adjoint channel's Kraus list: dagger each map. -/
def chanDaggerOps {κ α β : Type} (K : κ → Mat β α) : κ → Mat α β := fun i => dagger (K i)

theorem chan_dagger_dagger {κ α β : Type} (K : κ → Mat β α) :
    chanDaggerOps (chanDaggerOps K) = K := by
  funext i
  exact dagger_dagger (K i)

/-- Contravariance on a composite: `(Ψ∘Φ)† = Φ†∘Ψ†`. -/
theorem chan_dagger_comp {κ μ α β γ : Type} (βs : List β) (K : κ → Mat β α)
    (L : μ → Mat γ β) (p : κ × μ) :
    chanDaggerOps (compOps βs K L) p = mcomp βs (chanDaggerOps K p.1) (chanDaggerOps L p.2) :=
  dagger_comp βs (L p.2) (K p.1)

/-- The dagger reads the TP matrix on the other side: `Σᵢ KᵢKᵢ†`. -/
theorem tpSum_dagger_eq {κ α β : Type} (αs : List α) (κs : List κ) (K : κ → Mat β α) :
    tpSum αs κs (chanDaggerOps K)
      = msuml (κs.map (fun i => mcomp αs (K i) (dagger (K i)))) := by
  funext b b'
  rw [msuml_apply, map_map_apply]
  simp only [tpSum, chanDaggerOps, mcomp, dagger, C.conj_conj]

/-- **The channel dagger exchanges trace-preservation and unitality**: the
adjoint of a TP channel is unital, and vice versa. This is the general form of
the delicate clause below, and the reason the dagger does not preserve the
channel fragment. -/
theorem chan_dagger_tp_iff_unital {κ α β : Type} [DecidableEq β] (αs : List α)
    (κs : List κ) (K : κ → Mat β α) :
    IsTP αs κs (chanDaggerOps K) ↔ IsUnital αs κs K := by
  simp only [IsTP, IsUnital]
  rw [tpSum_dagger_eq]

/-! ## Scalar helpers -/

/-- `1 + 1 ≠ 1` in ℚ — the arithmetic that makes the maximally mixed
preparation fail to be trace-preserving when the traced factor has two
elements. -/
theorem one_add_one_ne_one : C.add C.one C.one ≠ C.one := by
  intro h
  have hre : (1 : Rat) + 1 = 1 := by
    have := congrArg C.re h
    simpa [C.add, C.one] using this
  have h1 : (1 : Rat) = 0 := Rat.add_right_cancel 1 (by rw [hre, Rat.zero_add])
  exact absurd h1 (by decide)

/-! ## `trace_out` and its adjoint `prepare(I)` -/

/-- The dictionary's `trace_out` clause as a Kraus list: `K_c[a,(a',c')] = δ_{aa'}δ_{cc'}`
traces the factor `γ` out. -/
def traceOutOps (α γ : Type) [DecidableEq α] [DecidableEq γ] : γ → Mat α (α × γ) :=
  fun c a p => C.mul (if p.1 = a then C.one else C.zero) (if p.2 = c then C.one else C.zero)

/-- The delta flip: `β`'s equality read the other way round. -/
theorem delta_flip {β : Type} [DecidableEq β] (b b' : β) :
    (if b' = b then C.one else C.zero) = if b = b' then C.one else C.zero := by
  by_cases h : b = b'
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right h]

/-- One inner sum of `trace_out`'s TP condition, collapsed over the row index:
the delta on the row forces `b = a`, leaving the deltas that name the factors. -/
theorem trace_out_inner {α γ : Type} [DecidableEq α] [DecidableEq γ]
    (αs : List α) (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs) (a a' : α) (c c' i : γ) :
    sumL (αs.map (fun b => C.mul
        (C.mul (if a = b then C.one else C.zero) (if c = i then C.one else C.zero))
        (C.mul (if a' = b then C.one else C.zero) (if c' = i then C.one else C.zero))))
      = C.mul (if c = i then C.one else C.zero)
          (C.mul (if a' = a then C.one else C.zero) (if c' = i then C.one else C.zero)) := by
  have hstep : ∀ b ∈ αs, C.mul
      (C.mul (if a = b then C.one else C.zero) (if c = i then C.one else C.zero))
      (C.mul (if a' = b then C.one else C.zero) (if c' = i then C.one else C.zero))
      = if b = a then C.mul (if c = i then C.one else C.zero)
          (C.mul (if a' = b then C.one else C.zero) (if c' = i then C.one else C.zero))
        else C.zero := by
    intro b _
    rw [C.mul_assoc]
    exact matId_mul_apply a b _
  rw [sumL_map_congr hstep]
  rw [sumL_map_ite a (fun b => C.mul (if c = i then C.one else C.zero)
    (C.mul (if a' = b then C.one else C.zero) (if c' = i then C.one else C.zero)))
    αs hndα (hcα a)]

/-- **`trace_out` is a channel** (TP): summing `K_c†K_c` over `c` gives the
identity on the source `α ⊗ γ`. -/
theorem trace_out_tp {α γ : Type} [DecidableEq α] [DecidableEq γ]
    (αs : List α) (γs : List γ) (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs)
    (hndγ : γs.Nodup) (hcγ : ∀ c, c ∈ γs) :
    IsTP αs γs (traceOutOps α γ) := by
  simp only [IsTP]
  funext p p'
  obtain ⟨a, c⟩ := p
  obtain ⟨a', c'⟩ := p'
  simp only [tpSum, traceOutOps, C.conj_mul, conj_delta]
  have houter : ∀ i ∈ γs, sumL (αs.map (fun b => C.mul
      (C.mul (if a = b then C.one else C.zero) (if c = i then C.one else C.zero))
      (C.mul (if a' = b then C.one else C.zero) (if c' = i then C.one else C.zero))))
      = C.mul (if c = i then C.one else C.zero)
          (C.mul (if a' = a then C.one else C.zero) (if c' = i then C.one else C.zero)) :=
    fun i _ => trace_out_inner αs hndα hcα a a' c c' i
  rw [sumL_map_congr houter]
  have hstep2 : ∀ i ∈ γs, C.mul (if c = i then C.one else C.zero)
      (C.mul (if a' = a then C.one else C.zero) (if c' = i then C.one else C.zero))
      = if i = c then C.mul (if a' = a then C.one else C.zero) (if c' = i then C.one else C.zero)
        else C.zero := by
    intro i _
    exact matId_mul_apply c i _
  rw [sumL_map_congr hstep2]
  rw [sumL_map_ite c (fun i => C.mul (if a' = a then C.one else C.zero)
    (if c' = i then C.one else C.zero)) γs hndγ (hcγ c)]
  rw [delta_flip a a', delta_flip c c', matId_kron_apply a a' c c']
  simp only [matId]

/-- `prepare(I)` — the maximally mixed preparation on the traced factor: the
adjoint of `trace_out`. -/
def prepareOps (α γ : Type) [DecidableEq α] [DecidableEq γ] : γ → Mat (α × γ) α :=
  chanDaggerOps (traceOutOps α γ)

/-- The adjoint of `trace_out` IS `prepare(I)`. -/
theorem trace_out_dagger_eq_prepare {α γ : Type} [DecidableEq α] [DecidableEq γ] :
    chanDaggerOps (traceOutOps α γ) = prepareOps α γ := rfl

/-- **The adjoint is unital** — because `trace_out` is TP, and the dagger
exchanges the two. -/
theorem prepare_unital {α γ : Type} [DecidableEq α] [DecidableEq γ]
    (αs : List α) (γs : List γ) (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs)
    (hndγ : γs.Nodup) (hcγ : ∀ c, c ∈ γs) :
    IsUnital αs γs (prepareOps α γ) := by
  simp only [IsUnital, prepareOps, chanDaggerOps]
  have h : msuml (γs.map (fun i => mcomp αs (dagger (traceOutOps α γ i))
        (dagger (dagger (traceOutOps α γ i)))))
      = msuml (γs.map (fun i => mcomp αs (dagger (traceOutOps α γ i))
        (traceOutOps α γ i))) :=
    msuml_map_congr (fun i _ => by rw [dagger_dagger])
  rw [h]
  rw [← tpSum_eq_msuml αs γs (traceOutOps α γ)]
  exact trace_out_tp αs γs hndα hcα hndγ hcγ

/-! ## Concrete runnable channels (anti-fiat)

A two-element basis `Bool` with the explicit enumeration `[true, false]`. Core
`Rat`'s operations are irreducible, so a `Fin 2` proof by evaluation is not
available (MEASURED, stage 1); `Bool` is the smallest index type core can
`cases` on, and the matrices are the dictionary's `swap` and `trace_out`
clauses at `d = 2`. -/

theorem bit_nodup : ([true, false] : List Bool).Nodup := by decide

theorem bit_complete : ∀ b : Bool, b ∈ ([true, false] : List Bool) := by
  intro b
  cases b <;> simp

/-- The dictionary's `swap` clause as a Kraus list: the permutation unitary
`[[0,1],[1,0]]` — TP and unital. -/
def bitSwapOps : Unit → Mat Bool Bool := fun _ i j => if i = j then C.zero else C.one

/-- **The `swap` channel is TP** — a concrete channel, not an interface. -/
theorem bit_swap_tp : IsTP ([true, false] : List Bool) [()] bitSwapOps := by
  simp only [IsTP]
  funext a a'
  simp only [tpSum]
  cases a <;> cases a' <;>
    simp [bitSwapOps, matId, sumL_cons, sumL_nil, C.conj_zero, C.conj_one, C.mul_one,
      C.mul_zero, C.add_zero, C.zero_add]

/-- **`trace_out` at `d = 2` is a channel** — the general theorem, run. -/
theorem bit_trace_out_tp :
    IsTP ([true, false] : List Bool) [true, false] (traceOutOps Bool Bool) :=
  trace_out_tp [true, false] [true, false] bit_nodup bit_complete bit_nodup bit_complete

/-- **The maximally mixed preparation is NOT trace-preserving** at `d = 2`: its
TP sum entry is `1 + 1`, and `1 + 1 ≠ 1` in ℚ. -/
theorem prepare_not_tp :
    ¬ IsTP (kronElems [true, false] [true, false]) [true, false]
        (prepareOps Bool Bool) := by
  intro h
  have hentry := congrFun (congrFun h false) false
  simp only [matId] at hentry
  simp [tpSum, prepareOps, chanDaggerOps, traceOutOps, dagger, kronElems, sumL_cons, sumL_nil,
    C.conj_zero, C.conj_one, C.conj_mul, C.conj_conj, C.mul_one, C.mul_zero, C.one_mul,
    C.zero_mul, C.add_zero, C.zero_add] at hentry
  exact one_add_one_ne_one hentry

/-- **`trace_out_dagger_eq_prepare_unit`** — the delicate clause of wall 2,
stated exactly (paper.md:209, ledger #1232): the adjoint of `trace_out` is
`prepare(I)`, the maximally mixed preparation on the traced factor. It is
UNITAL and it is NOT trace-preserving — the dagger exchanges the two classes,
which is why the channel fragment is not dagger-stable. Not smoothed: the
identity, the unitality and the refutation are all present. -/
theorem trace_out_dagger_eq_prepare_unit :
    (chanDaggerOps (traceOutOps Bool Bool) = prepareOps Bool Bool)
      ∧ IsUnital [true, false] [true, false] (prepareOps Bool Bool)
      ∧ ¬ IsTP (kronElems [true, false] [true, false]) [true, false]
          (prepareOps Bool Bool) :=
  ⟨trace_out_dagger_eq_prepare, prepare_unital [true, false] [true, false]
    bit_nodup bit_complete bit_nodup bit_complete, prepare_not_tp⟩
