/-
  Cpm/GrowColim.lean — THE LEVELWISE COLIMIT OF A GROWING ω-CHAIN (U4).

  `Cpm/Graded.lean` (U3) built ONE concrete growing chain: `obj n = Fin (n+1)`,
  the keep-first-coordinates embed as the tick, the graded law proved
  (`growChain`, `growChain_isLaw`). It stated NO colimit: over a growing chain
  the legs are embeddings and force nothing, and the ω-chain universal property
  of `Cpm/Colimit.lean` is leg-forced precisely because THAT chain's space is
  constant. This file supplies the missing half — and the shape of the answer is
  narrower than "the colimit of a growing chain", measured rather than smoothed:

  1. WHERE THE COLIMIT LIVES, AND WHY IT IS NOT THE LANE'S `Presheaf`.
     `Cpm/Presheaf.lean`'s `Presheaf` is CONTRAVARIANT: `res n m : obj m → obj n`
     is a channel `obj m → obj n` for `n ≤ m`, so its restriction goes from the
     BIG level to the small one. A growing family's restriction in that
     direction is "keep the first coordinates", which is not trace-preserving
     (`growContra_not_tp` at U3's concrete grain; `growColim_not_contra` here, in
     general, for every `n < m`). So the growing chain is NOT a chain in
     `[ωᵒᵖ, CPM]`: its stages cannot even be `Presheaf`s. The honest home is the
     COVARIANT one, U3's `GradedChain` (a functor `ω → CPM`), and that is where
     every statement below lives. This is the divergence from the unit's brief,
     stated here rather than papered over: "the colimit of a growing ω-chain"
     means a colimit of `GradedChain`s, not of `Presheaf`s.

  2. THE STAGE FAMILY, AND THE STABILIZATION LEMMA (proved first, measured).
     Stage `k` is the growing chain truncated at `k`: level `n` is
     `stgObj k n = growObj (min n k)`, so the level-`n` space grows with the
     stage only until the stage reaches `n`. `stgIdx_stab` is the measured
     claim — for every `k ≥ n`, `min n (k+1) = min n k` — and `stgObj_stab` says
     the level's space IS the finite stage `growObj n` from stage `n` on. Each
     stage is a graded chain (`growStage_isLaw`, the graded law at the action
     level). NOTHING here is a bijection or a quotient: the stage's step is the
     same `growRes` family U3 built, restricted to the truncated indices, so
     `growRes_tp`/`growRes_action` (U3, via `sumL_map_ite` at
     `Cpm/Mat.lean:158`) are the whole proof engine and no new `Fin` induction
     is needed.

  3. THE COLIMIT, COMPUTED LEVELWISE. `growColimChain` has level `n` = the
     stage-`n` level-`n` space (`stgObj n n`), its step is the embed, and it
     satisfies the graded law (`growColim_isLaw`). Each level is a FINITE stage:
     `growColim_dim` says its basis has length `n+1`, and `growColim_obj` says
     the space IS `growObj n` — so NO infinite-dimensional object is needed at
     any level, which is exactly the claim the brief asked for and the reason
     the levelwise computation is finite. What is NOT finite is the FAMILY: the
     levels' dimensions are unbounded (U3's `grow_unbounded`), so the union is a
     `GradedChain` and not an object of CPM(FdHilb) — the W3 fence restated.

     The level-`n` object is written at its OWN stage (`stgObj n n`, i.e.
     `growObj (min n n)`), not as `growObj n`. That is a convenience with a
     proof attached (`growColim_obj`, `Nat.min_self`), and it is what makes the
     colimit's own leg at stage `n` the IDENTITY PRESENTATION rather than an
     embed — the fact uniqueness turns on.

  4. THE UNIVERSAL PROPERTY (`growCocone_factors`, `growCocone_unique`).
     A cocone over the chain (`GrowCocone`) is a level- and stage-indexed family
     of CHANNELS out of each stage, natural in the level (`nat`) and commuting
     with the stage transitions (`cone`) — the growing analogue of
     `Cpm/Colimit.lean`'s `Cocone`, but with the stage index added because the
     spaces differ between stages. Every cocone factors through the colimit
     (`growCoconeFactor`/`growCocone_factors`), and the mediating arrow is
     UNIQUE, compared between two DIFFERENT transformations (`growCocone_unique`
     — the w293 F6 lesson: comparing an arrow with itself is green for any
     hypothesis). WHY UNIQUENESS HOLDS, stated rather than hidden: at stage `n`
     the colimit's own leg IS the identity presentation (`growColimLeg_self`),
     so the leg pins the mediating arrow's level-`n` component; and the legs are
     CONSTANT from the level on, which is stabilization used as a theorem
     (`growCoconeLeg_stab`). Factoring needs both: the leg past the level is the
     telescoped embed, and `growRes_action` collapses the telescope. So the
     universal property here is the universal property of a levelwise colimit of
     ω-chains whose restrictions STABILIZE — not a general colimit universal
     property, and NOT the ind-completion.

  5. WHAT THIS CLOSES, AND WHAT STAYS OPEN (PLAN.md §11 "U4").
     CLOSES: W3's growing-stream part INSIDE the covariant presheaf world — the
     solution object of a growing stream now exists as a levelwise colimit with
     finite levels, with its factoring direction and its uniqueness, and with the
     honest negative that the lane's contravariant `Presheaf` cannot host it.
     STAYS OPEN, named: Q1's uniqueness AT the ω-limit (still poseable, not
     answered — this file's uniqueness is the colimit's, not the guarded
     fixpoint's); the denotation bridge (the W3 object still denotes nothing
     here); the ind-completion as a CATEGORY (where the union is an object, which
     is what a reader who wants a colimit in `[ωᵒᵖ, CPM]` has to build);
     arbitrary-diagram colimits; coequalizers; a growing chain whose tick is a
     general channel rather than an isometry (there U3's per-arrow Kraus index
     genuinely does not collapse, which is what `GradedPresheaf`'s dependent `κ`
     is for — this file does not instantiate it).

  The falsifier is `notes/probes/falsify-growcolim.lean` (written first,
  committed first, 6cf26e4): the constant chain does not stabilize, the
  off-by-one truncation fails the law at stage `n`, the contravariant read is not
  TP, and two DIFFERENT level-1 channels agree at level 0. The `Fin`/`sumL`
  engine is U3's, cited not rebuilt.
-/
import Cpm.Graded

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. The stage family, and the stabilization lemma

Stage `k` is the growing chain truncated at `k`: level `n` lives in
`growObj (min n k)`, so it grows with the stage only until the stage reaches `n`.
The restriction and the stage transition are the SAME `growRes` family U3 built
(`Cpm/Graded.lean`), restricted to the truncated indices — which is why every
proof below is one instantiation of `growRes_tp`/`growRes_action` and no new
`Fin` induction is needed. -/

/-- Level `n` of stage `k`: dimension `min n k + 1`. -/
abbrev stgObj (k n : Nat) : Type := growObj (min n k)

/-- The stage's arrow `n → m` (`n ≤ m`): the embed, restricted to the truncated
indices. -/
def stgStep (k n m : Nat) : Mat (stgObj k m) (stgObj k n) := growRes (min m k) (min n k)

/-- The stage transition at level `n`: stage `k` into stage `k+1`. -/
def stgTrans (k n : Nat) : Mat (stgObj (k+1) n) (stgObj k n) := growRes (min n (k+1)) (min n k)

/-- **The stabilization lemma, at the index level**: once the stage reaches the
level, the level's index stops changing. This is the whole content of "each
level's colimit is a finite stage". -/
theorem stgIdx_stab (k n : Nat) (h : n ≤ k) : min n (k+1) = min n k := by
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left h]

/-- ... and at the level of SPACES: from stage `n` on, level `n` IS the finite
stage `growObj n`. -/
theorem stgObj_stab (k n : Nat) (h : n ≤ k) : stgObj k n = growObj n := by
  show growObj (min n k) = growObj n
  rw [Nat.min_eq_left h]

/-- The stage's arrow is a channel on the arrow region. -/
theorem stgStep_tp (k n m : Nat) (h : n ≤ m) :
    IsTP (growBasis (min m k)) [()] (fun _ => stgStep k n m) :=
  growRes_tp (min m k) (min n k) (by omega)

/-- The stage's arrows compose: the graded law's second clause, one
`growRes_action`. -/
theorem stgStep_comp (k n m j : Nat) (h1 : n ≤ m) (h2 : m ≤ j)
    (ρ : Mat (stgObj k n) (stgObj k n)) :
    chanApply (growBasis (min n k)) [()] (fun _ => stgStep k n j) ρ
      = chanApply (growBasis (min m k)) [()] (fun _ => stgStep k m j)
          (chanApply (growBasis (min n k)) [()] (fun _ => stgStep k n m) ρ) :=
  growRes_action (min j k) (min m k) (min n k) (by omega) (by omega) ρ

/-- **Stage `k` as a graded chain** (U3's `GradedChain`): the growing chain
truncated at `k`. -/
def growStage (k : Nat) : GradedChain where
  obj := stgObj k
  basis := fun n => growBasis (min n k)
  decEq := fun n => inferInstance
  κ := fun _ _ => Unit
  κs := fun _ _ => [()]
  step := fun n m _ => stgStep k n m
  step_tp := fun n m h => stgStep_tp k n m h

/-- **Each stage satisfies the graded law** — the stages are genuine objects,
not bookkeeping. -/
theorem growStage_isLaw (k : Nat) : IsGradedChainLaw (growStage k) :=
  ⟨fun n ρ => growRes_self_action (min n k) ρ,
   fun n m j h1 h2 ρ => stgStep_comp k n m j h1 h2 ρ⟩

/-! ## 2. The colimit family, computed levelwise

Level `n` of the colimit is level `n` of stage `n` — the stabilized finite
stage. The space is written `stgObj n n` (i.e. `growObj (min n n)`) rather than
`growObj n` so that the colimit's own leg at stage `n` is the identity
presentation definitionally; `growColim_obj` proves the two are the same space,
and `growColim_dim` gives the dimension. -/

/-- **The colimit of the growing chain**: level `n` is the stabilized finite
stage, the step is the embed. -/
def growColimChain : GradedChain where
  obj := fun n => stgObj n n
  basis := fun n => growBasis (min n n)
  decEq := fun n => inferInstance
  κ := fun _ _ => Unit
  κs := fun _ _ => [()]
  step := fun n m _ => growRes (min m m) (min n n)
  step_tp := fun n m h => growRes_tp (min m m) (min n n) (by omega)

/-- **The colimit family satisfies the graded law** — it is an object of the
covariant world, the thing the levelwise colimit is. -/
theorem growColim_isLaw : IsGradedChainLaw growColimChain :=
  ⟨fun n ρ => growRes_self_action (min n n) ρ,
   fun n m j h1 h2 ρ => growRes_action (min j j) (min m m) (min n n) (by omega) (by omega) ρ⟩

/-- **Each level of the colimit is FINITE**: dimension `n+1`. No
infinite-dimensional object is needed at any level. -/
theorem growColim_dim (n : Nat) : (growColimChain.basis n).length = n + 1 := by
  show (growBasis (min n n)).length = n + 1
  rw [grow_dim, Nat.min_self]

/-- ... and the level-`n` space IS `growObj n` (`min n n = n`). -/
theorem growColim_obj (n : Nat) : growColimChain.obj n = growObj n := by
  show growObj (min n n) = growObj n
  rw [Nat.min_self]

/-! ## 3. The legs, the cocone, and the universal property

The colimit's leg at stage `k`, level `n`: the embed from the truncated level
into the stabilized one. At stage `n` it is the identity presentation — the fact
uniqueness turns on. -/

/-- The colimit's own leg at stage `k`, level `n`. -/
def growColimLeg (k n : Nat) : Mat (growColimChain.obj n) (stgObj k n) :=
  growRes (min n n) (min n k)

/-- Every leg is a channel: the colimit's cocone is CPM-valued. -/
theorem growColimLeg_tp (k n : Nat) :
    IsTP (growColimChain.basis n) [()] (fun _ => growColimLeg k n) :=
  growRes_tp (min n n) (min n k) (by omega)

/-- **At stage `n` the leg IS the identity presentation** — the diagonal embed
acts as the identity, so the leg pins the mediating arrow. -/
theorem growColimLeg_self (n : Nat) (ρ : Mat (growColimChain.obj n) (growColimChain.obj n)) :
    chanApply (growColimChain.basis n) [()] (fun _ => growColimLeg n n) ρ = ρ :=
  growRes_self_action (min n n) ρ

/-- The leg is natural in the LEVEL: the stage's arrow and the colimit's step
agree on the leg (one `growRes_action` each side). -/
theorem growColimLeg_nat (k n m : Nat) (h : n ≤ m)
    (ρ : Mat (stgObj k n) (stgObj k n)) :
    chanApply (growBasis (min m k)) [()] (fun _ => growColimLeg k m)
        (chanApply (growBasis (min n k)) [()] (fun _ => stgStep k n m) ρ)
      = chanApply (growBasis (min n n)) [()] (fun _ => growRes (min m m) (min n n))
          (chanApply (growBasis (min n k)) [()] (fun _ => growColimLeg k n) ρ) := by
  show chanApply (growBasis (min m k)) [()] (fun _ => growRes (min m m) (min m k))
        (chanApply (growBasis (min n k)) [()] (fun _ => growRes (min m k) (min n k)) ρ)
      = chanApply (growBasis (min n n)) [()] (fun _ => growRes (min m m) (min n n))
          (chanApply (growBasis (min n k)) [()] (fun _ => growRes (min n n) (min n k)) ρ)
  rw [← growRes_action (min m m) (min m k) (min n k) (by omega) (by omega) ρ]
  rw [growRes_action (min m m) (min n n) (min n k) (by omega) (by omega) ρ]

/-- A natural transformation of graded chains: a level-indexed family of
CHANNELS, `G n → H n` (the growing analogue of `Cpm/Presheaf.lean`'s
`NatTrans`). -/
structure GTrans (G H : GradedChain) where
  κ : Type
  κs : List κ
  ops : (n : Nat) → κ → Mat (H.obj n) (G.obj n)
  tp : ∀ n, @IsTP κ (G.obj n) (H.obj n) (H.basis n) κs (ops n) (G.decEq n)

/-- **Naturality for graded chains**: `Φ_m ∘ G.step n m = H.step n m ∘ Φ_n`,
stated on every matrix (`ChanEq`'s discipline). -/
def IsGNatural (G H : GradedChain) (Φ : GTrans G H) : Prop :=
  ∀ (n m : Nat), n ≤ m → ∀ (ρ : Mat (G.obj n) (G.obj n)),
    chanApply (G.basis m) Φ.κs (Φ.ops m) (chanApply (G.basis n) (G.κs n m) (G.step n m) ρ)
      = chanApply (H.basis n) (H.κs n m) (H.step n m) (chanApply (G.basis n) Φ.κs (Φ.ops n) ρ)

/-- **A cocone over the growing chain**, with vertex `Q`: a leg at every
(stage, level), each a channel, natural in the LEVEL (`nat`) and commuting with
the STAGE transitions (`cone`). The stage index is what the constant-space
`Cocone` of `Cpm/Colimit.lean` does not need, because there the spaces are the
same at every level. -/
structure GrowCocone (Q : GradedChain) where
  κ : Type
  κs : List κ
  leg : (k n : Nat) → κ → Mat (Q.obj n) (stgObj k n)
  tp : ∀ k n, @IsTP κ (stgObj k n) (Q.obj n) (Q.basis n) κs (leg k n) ((growStage k).decEq n)
  nat : ∀ (k n m : Nat), n ≤ m → ∀ (ρ : Mat (stgObj k n) (stgObj k n)),
    chanApply (growBasis (min m k)) κs (leg k m)
        (chanApply (growBasis (min n k)) [()] (fun _ => stgStep k n m) ρ)
      = chanApply (Q.basis n) (Q.κs n m) (Q.step n m)
          (chanApply (growBasis (min n k)) κs (leg k n) ρ)
  cone : ∀ (k n : Nat) (ρ : Mat (stgObj k n) (stgObj k n)),
    chanApply (growBasis (min n k)) κs (leg k n) ρ
      = chanApply (growBasis (min n (k+1))) κs (leg (k+1) n)
          (chanApply (growBasis (min n k)) [()] (fun _ => stgTrans k n) ρ)

/-- **The colimit's own cocone**: the legs above. Its naturality is
`growColimLeg_nat` and its cone is one `growRes_action` — so the cocone structure
is inhabited by the colimit itself, not assumed. -/
def growColimCocone : GrowCocone growColimChain where
  κ := Unit
  κs := [()]
  leg := fun k n _ => growColimLeg k n
  tp := growColimLeg_tp
  nat := growColimLeg_nat
  cone := by
    intro k n ρ
    show chanApply (growBasis (min n k)) [()] (fun _ => growRes (min n n) (min n k)) ρ
      = chanApply (growBasis (min n (k+1))) [()] (fun _ => growRes (min n n) (min n (k+1)))
          (chanApply (growBasis (min n k)) [()] (fun _ => growRes (min n (k+1)) (min n k)) ρ)
    exact growRes_action (min n n) (min n (k+1)) (min n k) (by omega) (by omega) ρ

/-! ## 4. The factor, its naturality, and uniqueness -/

/-- The mediating arrow a cocone presents: the leg at stage `n`, level `n`. -/
def growCoconeFactor (Q : GradedChain) (co : GrowCocone Q) : GTrans growColimChain Q where
  κ := co.κ
  κs := co.κs
  ops n := co.leg n n
  tp n := co.tp n n

/-- **The legs are constant from the level on**: at a fixed level `ℓ`, the leg
at stage `k+d` acts as the leg at stage `k`, once the `d` stage transitions are
absorbed into the embed. This is stabilization used as a theorem, and it is what
lets an ARBITRARY cocone be factored (the colimit's legs telescope). -/
theorem growCoconeLeg_stab (Q : GradedChain) (co : GrowCocone Q) (ℓ : Nat) :
    ∀ (d k : Nat) (ρ : Mat (stgObj k ℓ) (stgObj k ℓ)),
      chanApply (growBasis (min ℓ k)) co.κs (co.leg k ℓ) ρ
        = chanApply (growBasis (min ℓ (k+d))) co.κs (co.leg (k+d) ℓ)
            (chanApply (growBasis (min ℓ k)) [()] (fun _ => growRes (min ℓ (k+d)) (min ℓ k)) ρ) := by
  intro d
  induction d with
  | zero =>
    intro k ρ
    rw [Nat.add_zero, growRes_self_action (min ℓ k) ρ]
  | succ d ih =>
    intro k ρ
    rw [ih k ρ]
    rw [growRes_action (min ℓ (k+(d+1))) (min ℓ (k+d)) (min ℓ k) (by omega) (by omega) ρ]
    exact co.cone (k+d) ℓ (chanApply (growBasis (min ℓ k)) [()] (fun _ => growRes (min ℓ (k+d)) (min ℓ k)) ρ)

/-- **The FACTORING direction**: the mediating arrow is natural. Two
`growRes_action`s collapse the telescope and the stage-`m` square. -/
theorem growCoconeFactor_nat (Q : GradedChain) (co : GrowCocone Q) (n m : Nat) (h : n ≤ m)
    (ρ : Mat (stgObj n n) (stgObj n n)) :
    chanApply (growBasis (min m m)) co.κs (co.leg m m)
        (chanApply (growBasis (min n n)) [()] (fun _ => growRes (min m m) (min n n)) ρ)
      = chanApply (Q.basis n) (Q.κs n m) (Q.step n m)
          (chanApply (growBasis (min n n)) co.κs (co.leg n n) ρ) := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  rw [growCoconeLeg_stab Q co n d n ρ]
  rw [← co.nat (n+d) n (n+d) (Nat.le_add_right n d)
    (chanApply (growBasis (min n n)) [()] (fun _ => growRes (min n (n+d)) (min n n)) ρ)]
  rw [show (fun _ => stgStep (n+d) n (n+d))
      = (fun _ => growRes (min (n+d) (n+d)) (min n (n+d))) from rfl]
  rw [← growRes_action (min (n+d) (n+d)) (min n (n+d)) (min n n) (by omega) (by omega) ρ]

/-- Every cocone over the growing chain factors through the colimit as a
natural transformation of graded chains. -/
theorem growCocone_factors (Q : GradedChain) (co : GrowCocone Q) :
    IsGNatural growColimChain Q (growCoconeFactor Q co) :=
  fun n m h ρ => growCoconeFactor_nat Q co n m h ρ

/-- **The UNIQUENESS direction**, stated between two DIFFERENT natural
transformations: if `Ξ` and `Ξ'` both agree with the cocone's legs after the
colimit's own leg (the factoring triangle `Ξ ∘ ι_n = leg_n`, and `ι_n` is the
identity presentation), then they agree with EACH OTHER on every matrix.

Why two arrows and not "`Ξ` equals the legs": comparing an arrow with itself is
green for any hypothesis (the w293 F6 lesson). The content is that the mediating
arrow is FORCED — its level-`n` action is pinned by the leg at level `n`, for
every `n`. -/
theorem growCocone_unique (Q : GradedChain) (co : GrowCocone Q)
    (Ξ Ξ' : GTrans growColimChain Q)
    (hΞ : ∀ (n : Nat) (ρ : Mat (growColimChain.obj n) (growColimChain.obj n)),
      chanApply (growColimChain.basis n) Ξ.κs (Ξ.ops n)
          (chanApply (growColimChain.basis n) [()] (fun _ => growColimLeg n n) ρ)
        = chanApply (growBasis (min n n)) co.κs (co.leg n n) ρ)
    (hΞ' : ∀ (n : Nat) (ρ : Mat (growColimChain.obj n) (growColimChain.obj n)),
      chanApply (growColimChain.basis n) Ξ'.κs (Ξ'.ops n)
          (chanApply (growColimChain.basis n) [()] (fun _ => growColimLeg n n) ρ)
        = chanApply (growBasis (min n n)) co.κs (co.leg n n) ρ) :
    ∀ (n : Nat), ChanEq (growColimChain.basis n) Ξ.κs (Ξ.ops n) Ξ'.κs (Ξ'.ops n) := by
  intro n ρ
  calc chanApply (growColimChain.basis n) Ξ.κs (Ξ.ops n) ρ
      = chanApply (growColimChain.basis n) Ξ.κs (Ξ.ops n)
          (chanApply (growColimChain.basis n) [()] (fun _ => growColimLeg n n) ρ) := by
        rw [growColimLeg_self n ρ]
    _ = chanApply (growBasis (min n n)) co.κs (co.leg n n) ρ := hΞ n ρ
    _ = chanApply (growColimChain.basis n) Ξ'.κs (Ξ'.ops n)
          (chanApply (growColimChain.basis n) [()] (fun _ => growColimLeg n n) ρ) := (hΞ' n ρ).symm
    _ = chanApply (growColimChain.basis n) Ξ'.κs (Ξ'.ops n) ρ := by
        rw [growColimLeg_self n ρ]

/-! ## 5. The negative half: not a presheaf in the contravariant direction -/

/-- A column of the embed above the truncated level is zero — the entry the
negative half evaluates. -/
theorem growRes_zero_col (n m : Nat) (a : growObj n) (b : growObj m) (hb : n < b.val) :
    growRes n m a b = C.zero := by
  have ha : a.val < n + 1 := a.isLt
  simp only [growRes]
  rw [ite_eq_right (fun hh => by omega)]

/-- **The NEGATIVE half, in general**: for every `n < m` the colimit's
restriction read in the CONTRAVARIANT (presheaf) direction is not a channel, so
the levelwise colimit is not an object of `Cpm/Presheaf.lean`'s `Presheaf` — its
stages could not even be presheaves. This is U3's `growContra_not_tp`
generalized off the `(0,1)` instance. -/
theorem growColim_not_contra (n m : Nat) (h : n < m) :
    ¬ IsTP (growBasis n) [()] (fun _ => growRes n m) := by
  intro ht
  let b : growObj m := ⟨n+1, by omega⟩
  have hbv : b.val = n + 1 := rfl
  have hentry := congrFun (congrFun ht b) b
  have hzero : tpSum (growBasis n) [()] (fun _ => growRes n m) b b = C.zero := by
    simp only [tpSum, List.map_cons, List.map_nil, sumL_cons, sumL_nil, C.add_zero]
    rw [sumL_map_eq_zero (growBasis n) _
      (fun a _ => by
        rw [growRes_zero_col n m a b (by rw [hbv]; omega)]
        simp only [C.conj_zero, C.zero_mul])]
  have hone : matId (growObj m) b b = C.one := by simp [matId]
  rw [hzero, hone] at hentry
  exact one_ne_zero_C hentry.symm

/-! ## 6. The headline

What the unit proves about the growing chain's levelwise colimit, as one compiled
statement — and nothing more. -/

/-- **`grow_chain_colimit`** — the levelwise colimit of the growing ω-chain:

(a) STABILIZATION: at fixed level `n` the stage family stops growing at stage
    `n`, in the index and in the space;
(b) the STAGES are graded chains and the COLIMIT is one, with every level a
    FINITE stage (`n+1`-dimensional) whose space is `growObj n`;
(c) the UNIVERSAL PROPERTY: every cocone factors through it as a natural
    transformation, uniquely between two different arrows;
(d) the NEGATIVE: read contravariantly the restriction is not a channel, so this
    is NOT a colimit in the lane's `Presheaf` category.

There is no ind-completion, no arbitrary-diagram colimit and no guarded-fixpoint
uniqueness in this conjunction — see the header and PLAN.md §11. -/
theorem grow_chain_colimit :
    (∀ (k n : Nat), n ≤ k → min n (k+1) = min n k)
      ∧ (∀ (k n : Nat), n ≤ k → stgObj k n = growObj n)
      ∧ (∀ k : Nat, IsGradedChainLaw (growStage k))
      ∧ IsGradedChainLaw growColimChain
      ∧ (∀ n : Nat, (growColimChain.basis n).length = n + 1)
      ∧ (∀ n : Nat, growColimChain.obj n = growObj n)
      ∧ (∀ (Q : GradedChain) (co : GrowCocone Q),
          IsGNatural growColimChain Q (growCoconeFactor Q co))
      ∧ (∀ (Q : GradedChain) (co : GrowCocone Q) (Ξ Ξ' : GTrans growColimChain Q),
          (∀ (n : Nat) (ρ : Mat (growColimChain.obj n) (growColimChain.obj n)),
            chanApply (growColimChain.basis n) Ξ.κs (Ξ.ops n)
                (chanApply (growColimChain.basis n) [()] (fun _ => growColimLeg n n) ρ)
              = chanApply (growBasis (min n n)) co.κs (co.leg n n) ρ) →
          (∀ (n : Nat) (ρ : Mat (growColimChain.obj n) (growColimChain.obj n)),
            chanApply (growColimChain.basis n) Ξ'.κs (Ξ'.ops n)
                (chanApply (growColimChain.basis n) [()] (fun _ => growColimLeg n n) ρ)
              = chanApply (growBasis (min n n)) co.κs (co.leg n n) ρ) →
          ∀ (n : Nat), ChanEq (growColimChain.basis n) Ξ.κs (Ξ.ops n) Ξ'.κs (Ξ'.ops n))
      ∧ (∀ (n m : Nat), n < m → ¬ IsTP (growBasis n) [()] (fun _ => growRes n m)) :=
  ⟨stgIdx_stab, stgObj_stab, growStage_isLaw, growColim_isLaw, growColim_dim, growColim_obj,
   growCocone_factors, growCocone_unique, growColim_not_contra⟩
