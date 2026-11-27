/-
  Cpm/Instance.lean — a concrete inhabitant of the skeleton: the basis `Fin 2`,
  the Hadamard and swap matrices, and the stage-1 laws running on them.

  Anti-fiat (PLAN.md §6): the skeleton is not an interface — these are real
  matrices and the general theorems are *applied* to them. The facts below
  deliberately avoid evaluating rational arithmetic: core `Rat`'s operations
  are `@[irreducible]` and `List.finRange` reduces through `List.ofFn`, so the
  kernel cannot compute a concrete entry (MEASURED; see the stage-1 report).
  The concrete numbers were therefore checked by the independent probe the
  report records, not by `decide` here.
-/
import Cpm.Dagger

/-- The two-element basis: the plan's `Hilb := Fin 2`. -/
def fin2 : List (Fin 2) := List.finRange 2

theorem fin2_nodup : fin2.Nodup := List.nodup_finRange 2

theorem fin2_complete : ∀ i : Fin 2, i ∈ fin2 := fun i => List.mem_finRange i

/-- The Hadamard matrix over `Fin 2`. -/
def hadamard : Mat (Fin 2) (Fin 2) :=
  fun i j => if i = 0 then C.one else if j = 0 then C.one else C.neg C.one

/-- The swap matrix over `Fin 2`, which does not commute with `hadamard`. -/
def swap : Mat (Fin 2) (Fin 2) := fun i j => if i = j then C.zero else C.one

theorem hadamard_00 : hadamard 0 0 = C.one := by simp [hadamard]

theorem hadamard_11 : hadamard 1 1 = C.neg C.one := by simp [hadamard]

theorem swap_00 : swap 0 0 = C.zero := by simp [swap]

theorem swap_01 : swap 0 1 = C.one := by simp [swap]

/-- The dagger law on the concrete Hadamard matrix. -/
theorem hadamard_dagger_dagger : dagger (dagger hadamard) = hadamard :=
  dagger_dagger hadamard

/-- The dagger's contravariance on concrete data. -/
theorem hadamard_swap_dagger_comp :
    dagger (mcomp fin2 hadamard swap) = mcomp fin2 (dagger swap) (dagger hadamard) :=
  dagger_comp fin2 hadamard swap

/-- `id_left` on the concrete basis — this is what `fin2_nodup` and
`fin2_complete` are for. -/
theorem hadamard_id_left : mcomp fin2 (matId (Fin 2)) hadamard = hadamard :=
  id_left fin2 fin2_nodup fin2_complete hadamard

/-- The tensor law on concrete data. -/
theorem hadamard_swap_trace_kron :
    trace (kronElems fin2 fin2) (kron hadamard swap)
      = C.mul (trace fin2 hadamard) (trace fin2 swap) :=
  trace_kron fin2 fin2 hadamard swap

/-- `IsPSD` is inhabited: the identity is a Hermitian square. -/
theorem identity_isPSD : IsPSD fin2 (matId (Fin 2)) := by
  refine ⟨matId (Fin 2), ?_⟩
  rw [dagger_id]
  exact (id_left fin2 fin2_nodup fin2_complete (matId (Fin 2))).symm

/-- ... so `psd_trace_nonneg` has a concrete instance, not only a statement. -/
theorem identity_trace_nonneg : C.IsNonneg (trace fin2 (matId (Fin 2))) :=
  psd_trace_nonneg fin2 identity_isPSD
