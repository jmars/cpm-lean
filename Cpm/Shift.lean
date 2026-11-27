/-
  Cpm/Shift.lean — the shift `▷` on presheaves and on natural transformations,
  and WALL 2 as a theorem pair.

  `▷` is precomposition with the successor: `(▷F) n = F (n+1)`, "one tick
  later". `shift_functor` proves it is a functor (it preserves the presheaf law
  and the identity and composition of natural transformations) and
  `shift_naturality` proves that it carries a natural transformation to a
  natural transformation — the two halves of "the functor category
  [ωᵒᵖ, CPM] has a shift".

  Then the stage's centre, wall 2 as a THEOREM PAIR:

  * `dagger_shift_commutes` — `(▷Φ)† = ▷(Φ†)` pointwise, the 8/8 that
    channel-sim's `exp_dagger_tower` MEASURED. Its substance is trivial and
    stated as such: the dagger acts on the channel, the shift on the index, so
    they commute level by level.

  * `guarded_dagger_contravariant` — the FORWARD guardedness square is not
    preserved; the dagger of a guarded family is guarded only in the
    TRANSPOSED orientation, with the tick pair travelling daggered. That is the
    measured contravariance (ledger #1088/#1226, paper.md:209), and the
    transposed form is the one proved — never the forward one by fiat
    (PLAN.md §7's fence).

  BOTH orientations are defined explicitly (`GuardedForward`,
  `GuardedTransposed`) so that the variance is a typed statement and not a
  hidden convention. The forward square for a daggered family is not merely
  unproved: it does not typecheck, because `dagger (Φ n)` has the OPPOSITE
  variance (`Mat A B`, not `Mat B A`). `Cpm/Tower.lean` compiles the
  substantive half of that — the daggered level of the concrete tower is not
  trace-preserving, so no re-typing rescues it.
-/
import Cpm.Presheaf
import Cpm.Omega

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## `▷` on presheaves and natural transformations -/

/-- `▷P`: the shift of a presheaf, `(▷P) n = P (n+1)`. -/
def shiftP (P : Presheaf) : Presheaf where
  obj n := P.obj (n + 1)
  basis n := P.basis (n + 1)
  decEq n := P.decEq (n + 1)
  κ := P.κ
  κs := P.κs
  res n m := P.res (n + 1) (m + 1)
  res_tp n m := P.res_tp (n + 1) (m + 1)

/-- `▷Φ`: the shift of a natural transformation, levelwise. -/
def shiftNT {P Q : Presheaf} (Φ : NatTrans P Q) : NatTrans (shiftP P) (shiftP Q) where
  κ := Φ.κ
  κs := Φ.κs
  ops n := Φ.ops (n + 1)
  tp n := Φ.tp (n + 1)

/-- `▷` preserves the presheaf law: shifting a presheaf's levels and arrows one
tick later leaves the functoriality square intact. -/
theorem shift_isPresheaf {P : Presheaf} (h : IsPresheaf P) : IsPresheaf (shiftP P) := by
  obtain ⟨hid, hcomp⟩ := h
  exact ⟨fun n ρ => hid (n + 1) ρ,
    fun n m k h1 h2 ρ =>
      hcomp (n + 1) (m + 1) (k + 1) (Nat.succ_le_succ h1) (Nat.succ_le_succ h2) ρ⟩

/-- `▷` preserves the identity natural transformation (levelwise: the identity
channel one tick later IS the identity channel of the shifted presheaf). -/
theorem shift_idNT (P : Presheaf) (hnd : ∀ n, (P.basis n).Nodup)
    (hc : ∀ n a, a ∈ P.basis n) (n : Nat) :
    (shiftNT (idNT P hnd hc)).ops n
      = (idNT (shiftP P) (fun n => hnd (n + 1)) (fun n a => hc (n + 1) a)).ops n := rfl

/-- `▷` preserves composition of natural transformations (levelwise: the
composite's level `n+1` ops ARE the composite of the shifted levels). -/
theorem shift_compNT {P Q R : Presheaf} (Ψ : NatTrans Q R) (Φ : NatTrans P Q)
    (hndQ : ∀ n, (Q.basis n).Nodup) (hcQ : ∀ n b, b ∈ Q.basis n) (n : Nat) :
    (shiftNT (compNT Ψ Φ hndQ hcQ)).ops n
      = (compNT (shiftNT Ψ) (shiftNT Φ) (fun n => hndQ (n + 1))
          (fun n b => hcQ (n + 1) b)).ops n := rfl

/-- **`shift_functor`** — `▷` is a functor on the presheaf category: it
preserves the presheaf law, identities, and composition. The index-level half
is `omega_shift_functor` (`Cpm/Omega.lean`); this is the level of presheaves
and natural transformations. -/
theorem shift_functor :
    (∀ (P : Presheaf), IsPresheaf P → IsPresheaf (shiftP P))
      ∧ (∀ (P : Presheaf) (hnd : ∀ n, (P.basis n).Nodup)
          (hc : ∀ n a, a ∈ P.basis n) (n : Nat),
          (shiftNT (idNT P hnd hc)).ops n
            = (idNT (shiftP P) (fun n => hnd (n + 1)) (fun n a => hc (n + 1) a)).ops n)
      ∧ (∀ (P Q R : Presheaf) (Ψ : NatTrans Q R) (Φ : NatTrans P Q)
          (hndQ : ∀ n, (Q.basis n).Nodup) (hcQ : ∀ n b, b ∈ Q.basis n) (n : Nat),
          (shiftNT (compNT Ψ Φ hndQ hcQ)).ops n
            = (compNT (shiftNT Ψ) (shiftNT Φ) (fun n => hndQ (n + 1))
                (fun n b => hcQ (n + 1) b)).ops n) :=
  ⟨fun P h => shift_isPresheaf h, shift_idNT,
    fun P Q R Ψ Φ hndQ hcQ n => shift_compNT Ψ Φ hndQ hcQ n⟩

/-- **`shift_naturality`** — the shift of a natural transformation is natural:
`▷` carries `Φ : F ⟶ G` to `▷Φ : ▷F ⟶ ▷G` in the functor category. The square
at `n ≤ m` is the original square at `n+1 ≤ m+1`. -/
theorem shift_naturality {P Q : Presheaf} {Φ : NatTrans P Q} (h : IsNatural P Q Φ) :
    IsNatural (shiftP P) (shiftP Q) (shiftNT Φ) := by
  intro n m hle ρ
  exact h (n + 1) (m + 1) (Nat.succ_le_succ hle) ρ

/-! ## Level families, the dagger, and the two guardedness orientations -/

/-- A level family of CP maps `A → B` with a FIXED Kraus index — the shape a
tower has. Not a `NatTrans`: a tower is a family of channels over ω's index,
and it need not come from a presheaf morphism (and the daggered family below is
not even a family of CHANNELS). -/
structure LevelFam (A B κ : Type) where
  /-- The Kraus list of each level. -/
  κs : List κ
  /-- The level's Kraus ops. -/
  ops : Nat → κ → Mat B A

namespace LevelFam

/-- The shift of a level family: `(▷Φ) n = Φ (n+1)`. -/
def shift {A B κ : Type} (Φ : LevelFam A B κ) : LevelFam A B κ :=
  ⟨Φ.κs, fun n => Φ.ops (n + 1)⟩

/-- The pointwise dagger: a family of CP maps in the OPPOSITE variance. It is
not a `LevelFam B A κ`-of-channels claim: the dagger of a TP channel is unital,
not TP (`chan_dagger_tp_iff_unital`), which is exactly wall 2's asymmetry. -/
def dagger {A B κ : Type} (Φ : LevelFam A B κ) : LevelFam B A κ :=
  ⟨Φ.κs, fun n j => _root_.dagger (Φ.ops n j)⟩

end LevelFam

/-- **`dagger_shift_commutes`** — WALL 2's pointwise commutation, the 8/8 that
channel-sim's `exp_dagger_tower` measured: `(▷Φ)† = ▷(Φ†)` at every level. The
substance is trivial and stated as such (the dagger acts on the channel, the
shift on the index, so the levels are independent); what is NOT trivial, and
what the next theorem states, is the ORIENTATION of the guardedness square. -/
theorem dagger_shift_commutes {A B κ : Type} (Φ : LevelFam A B κ) (n : Nat) (j : κ) :
    (Φ.shift).dagger.ops n j = (Φ.dagger).shift.ops n j := rfl

/-- **Forward guardedness** (channel-sim's D4): `Φ_{n+1} ∘ T_A = T_B ∘ Φ_n`.
Written as an equality of the two composites' KRAUS OPS — the level-`n+1`
composite read at `(i,j)`, the level-`n` composite at `(j,i)`, which is the same
square with the index pair named the other way round (this lane's `compOps`
carries the product index in the order the factors were applied). This is the
TRANSMISSION orientation: the tick travels forward across the family.

The two ticks share their Kraus index type `κT`. That is not cosmetic: the two
composites are indexed by `κT × κ` and `κ × κT`, so an ops-level square needs a
way to name the same pair on both sides, and a shared index type is the honest
way to say it. (The action-level square would need no such thing, but then the
dagger step would need the Hilbert–Schmidt adjunction's uniqueness — the
stage-3 report records that as the reason for the ops-level statement.) -/
def GuardedForward {A B κT κ : Type} (As : List A) (Bs : List B)
    (TA : κT → Mat A A) (TB : κT → Mat B B) (Φ : Nat → κ → Mat B A) : Prop :=
  ∀ (n : Nat) (i : κT) (j : κ), mcomp As (Φ (n + 1) j) (TA i) = mcomp Bs (TB i) (Φ n j)

/-- **Transposed guardedness**: the same square read in the OPPOSITE variance,
with the tick pair travelling daggered — `Ψ_{n+1} then T_A† = T_B† then Ψ_n`.
This is the orientation the dagger of a guarded family inhabits, and the only
one that is type-correct for it: `Ψ` has rows `A` and columns `B`, so a
`GuardedForward` statement about `Ψ` would need `Mat B A`. -/
def GuardedTransposed {A B κT κ : Type} (As : List A) (Bs : List B)
    (TA : κT → Mat A A) (TB : κT → Mat B B) (Ψ : Nat → κ → Mat A B) : Prop :=
  ∀ (n : Nat) (i : κT) (j : κ),
    mcomp As (_root_.dagger (TA i)) (Ψ (n + 1) j) = mcomp Bs (Ψ n j) (_root_.dagger (TB i))

/-- **`guarded_dagger_contravariant`** — WALL 2 as a theorem, the half that
holds: the dagger of a forward-guarded family is guarded in the TRANSPOSED
orientation, with the tick pair travelling daggered. The proof is the dagger of
the square, and `dagger_comp` is what reverses the composition — the
contravariance IS that reversal.

The forward orientation for the daggered family is not a missing theorem: it is
not a statement at all, because `dagger (Φ n)` has variance `Mat A B` where
`GuardedForward` demands `Mat B A`. `Cpm/Tower.lean` compiles the substantive
refutation — the daggered level is not trace-preserving, so no re-typing of the
square could rescue it. -/
theorem guarded_dagger_contravariant {A B κT κ : Type} (As : List A) (Bs : List B)
    (TA : κT → Mat A A) (TB : κT → Mat B B) (Φ : Nat → κ → Mat B A)
    (h : GuardedForward As Bs TA TB Φ) :
    GuardedTransposed As Bs TA TB (fun n j => _root_.dagger (Φ n j)) := by
  intro n i j
  have h' := congrArg _root_.dagger (h n i j)
  rw [dagger_comp, dagger_comp] at h'
  exact h'
