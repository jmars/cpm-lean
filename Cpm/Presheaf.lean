/-
  Cpm/Presheaf.lean — presheaves on ω valued in CPM, and their natural
  transformations.

  A presheaf `F : ωᵒᵖ → CPM` is, concretely: an object family `F n`, a basis
  enumeration for each level, and a RESTRICTION CHANNEL `ρ_{n≤m} : F m → F n`
  for every arrow `n ≤ m` of ω. Valuing in CPM is what makes the restrictions
  *channels* rather than arbitrary matrices: each carries its TP proof
  (`res_tp`), so a presheaf here is a presheaf of quantum channels, not of
  linear maps.

  Functoriality is NOT a structure field. `IsPresheaf` is a predicate and the
  concrete instance's proof is a theorem (`Cpm/Tower.lean`), so the DATA and
  the LAW stay separable: the stage's anti-fiat check is the theorem, and a
  structure field would have made "is this a presheaf?" a matter of what
  typechecked at construction time rather than a compiled claim.

  Restriction maps take NO proof argument (`res : (n m : Nat) → κ → ...`, total
  in `n m`; the arrow is a hypothesis of the law). That is deliberate: with a
  proof argument every naturality square would need a `proof_irrel` rewrite,
  and `▷` (`Cpm/Shift.lean`) would be about proof terms instead of about
  channels.

  A natural transformation is a level-indexed family of CHANNELS commuting
  with the restrictions — the naturality square is stated as equality of
  ACTIONS (`ChanEq`), because a Kraus list is not a canonical presentation of
  its map: this is channel-sim's D4 discipline ("a map equality, not a syntax
  comparison"), and it is why `IsNatural` quantifies over every `ρ`.
-/
import Cpm.Kraus

set_option linter.unusedSimpArgs false

/-- Two Kraus lists present the SAME CP map when they agree on every matrix.
The probe's rule (channel-sim D4): channel equality is decided on an operator
basis, never by comparing syntax.

USED IN A STATEMENT: `Cpm/Fixpoint.lean`'s `colim_unique` states the ω-chain
colimit's uniqueness as a `ChanEq` (the forced restriction family agrees with
the colimit's on every matrix). `IsPresheaf` and `IsNatural` below INLINE the
same `∀ ρ` shape instead of routing through this definition, and that is
deliberate rather than an oversight: their identity clause's right side is `ρ`
itself, not `chanApply id ρ`, so routing it through `ChanEq` would need
`chanApply_idOps` inside the law and would stop `towerP_isPresheaf` from being
the one-line term it is. This def is the named form of the discipline; the laws
are the same shape written out. -/
def ChanEq {A B κ μ : Type} (As : List A) (κs : List κ) (K : κ → Mat B A)
    (μs : List μ) (L : μ → Mat B A) : Prop :=
  ∀ ρ : Mat A A, chanApply As κs K ρ = chanApply As μs L ρ

/-- **The data of a presheaf on ω valued in CPM.** `res n m` is the restriction
`F m → F n` (contravariant: a bigger level restricts to a smaller one); it is a
CHANNEL, so `res_tp` is its trace-preservation proof. -/
structure Presheaf where
  /-- The object family: a finite-dimensional space at each level. -/
  obj : Nat → Type
  /-- A basis enumeration at each level (the sums run over explicit lists). -/
  basis : (n : Nat) → List (obj n)
  /-- Decidable equality at each level, for `matId`. -/
  decEq : (n : Nat) → DecidableEq (obj n)
  /-- The Kraus index of the restriction channels. -/
  κ : Type
  /-- The Kraus list of the restriction channels. -/
  κs : List κ
  /-- The restriction channel `F m → F n`, as Kraus ops. -/
  res : (n m : Nat) → κ → Mat (obj n) (obj m)
  /-- Each restriction is trace-preserving: the presheaf is CPM-valued. -/
  res_tp : ∀ (n m : Nat), @IsTP κ (obj m) (obj n) (basis n) κs (res n m) (decEq m)

/-- **The presheaf law** (functoriality of the restrictions): the identity level
restricts to the identity channel, and a two-step restriction is the composite
of the one-step ones. Both are equalities of ACTIONS (`ChanEq`), so a presheaf
may present its restrictions by any Kraus list for the same map. -/
def IsPresheaf (P : Presheaf) : Prop :=
  (∀ (n : Nat) (ρ : Mat (P.obj n) (P.obj n)),
      chanApply (P.basis n) P.κs (P.res n n) ρ = ρ)
  ∧ (∀ (n m k : Nat), n ≤ m → m ≤ k → ∀ (ρ : Mat (P.obj k) (P.obj k)),
      chanApply (P.basis k) P.κs (P.res n k) ρ
        = chanApply (P.basis m) P.κs (P.res n m)
            (chanApply (P.basis k) P.κs (P.res m k) ρ))

/-- A natural transformation `F ⟶ G`: a level-indexed family of CHANNELS
`Φ n : F n → G n`. (`ops n` has rows `G.obj n` and columns `F.obj n`.) -/
structure NatTrans (P Q : Presheaf) where
  /-- The Kraus index of the level channels. -/
  κ : Type
  /-- The Kraus list of the level channels. -/
  κs : List κ
  /-- The level channel `F n → G n`, as Kraus ops. -/
  ops : (n : Nat) → κ → Mat (Q.obj n) (P.obj n)
  /-- Every level is a channel. -/
  tp : ∀ n, @IsTP κ (P.obj n) (Q.obj n) (Q.basis n) κs (ops n) (P.decEq n)

/-- **Naturality**: `Φ` commutes with the restrictions. At the arrow `n ≤ m`,
`Φ_n ∘ ρ^F_{n≤m} = ρ^G_{n≤m} ∘ Φ_m`, stated on every matrix (an action
equality, `ChanEq`). -/
def IsNatural (P Q : Presheaf) (Φ : NatTrans P Q) : Prop :=
  ∀ (n m : Nat), n ≤ m → ∀ (ρ : Mat (P.obj m) (P.obj m)),
    chanApply (P.basis n) Φ.κs (Φ.ops n) (chanApply (P.basis m) P.κs (P.res n m) ρ)
      = chanApply (Q.basis m) Q.κs (Q.res n m) (chanApply (P.basis m) Φ.κs (Φ.ops m) ρ)

/-- The identity natural transformation: the identity channel at every level.
It needs the basis to be a genuine basis (no duplicates, complete), because
`id_left` does. -/
def idNT (P : Presheaf) (hnd : ∀ n, (P.basis n).Nodup) (hc : ∀ n a, a ∈ P.basis n) :
    NatTrans P P where
  κ := Unit
  κs := [()]
  ops n := @idOps (P.obj n) (P.decEq n)
  tp n := @id_channel (P.obj n) (P.decEq n) (P.basis n) (hnd n) (hc n)

/-- Composition of natural transformations, levelwise (the Kraus product). -/
def compNT {P Q R : Presheaf} (Ψ : NatTrans Q R) (Φ : NatTrans P Q)
    (hndQ : ∀ n, (Q.basis n).Nodup) (hcQ : ∀ n b, b ∈ Q.basis n) : NatTrans P R where
  κ := Φ.κ × Ψ.κ
  κs := kronElems Φ.κs Ψ.κs
  ops n := compOps (Q.basis n) (Φ.ops n) (Ψ.ops n)
  tp n := @tp_comp (Φ.κ) (Ψ.κ) (P.obj n) (Q.obj n) (R.obj n) (P.decEq n) (Q.decEq n)
    (P.basis n) (Q.basis n) (R.basis n) Φ.κs Ψ.κs (Φ.ops n) (Ψ.ops n)
    (hndQ n) (hcQ n) (Φ.tp n) (Ψ.tp n)

/-! ## The action of the identity channel

The one lemma every concrete instance below needs: applying `idOps` changes
nothing. It is `id_left` under the `chanApply` presentation. -/

/-- A one-term matrix sum is its term. -/
theorem msuml_singleton {α β : Type} (M : Mat α β) : msuml [M] = M := by
  funext a b
  simp [msuml, sumL, C.add_zero]

/-- `chanApply` of the identity Kraus list is the identity map. -/
theorem chanApply_idOps {A : Type} [DecidableEq A] (As : List A) (hnd : As.Nodup)
    (hc : ∀ a, a ∈ As) (ρ : Mat A A) :
    chanApply As [()] (idOps A) ρ = ρ := by
  simp only [chanApply, idOps, List.map_cons, List.map_nil, kSandwich]
  rw [msuml_singleton, dagger_id, id_right As hnd hc, id_left As hnd hc]
