/-
  Cpm/Graded.lean — GROWING-SPACE chains: the graded shapes, and ONE concrete
  growing chain over `obj n = Fin (n+1)` with the embed tick.

  Stage 4 (`Cpm/Fixpoint.lean`) built ω-chain colimits for a chain whose space
  is CONSTANT in `n`; U1/U2 (`Cpm/Colimit.lean`) added that chain's factoring
  direction and CPM's finite coproducts, and both said so in their headers:
  growing-space chains were the named-not-built part, "where a stream of
  growing dimension would live". This file is that unit. What it can honestly
  claim is narrower than "the colimit of a growing chain", and the narrowing is
  measured here rather than smoothed:

  1. THE SHAPES. `GradedPresheaf` is the per-arrow-Kraus-index form of a
     presheaf on ω (`κ : Nat → Nat → Type`, so the `j`-fold composite's index
     can genuinely be a `j`-fold product) and `IsGradedLaw` is its functoriality
     at the ACTION level (`∀ ρ`, `ChanEq`'s discipline) — the shape that needs
     no Kraus-index equality, which is why the dependent reindex is affordable
     at statement level. Both are exactly the shapes priced in
     `handoff-cpm-colimits-plan` (c).

  2. WHY THE CONCRETE CHAIN IS THE MIRROR. `GradedPresheaf.res n m` is typed
     `Mat (obj n) (obj m)`, i.e. a channel `obj m → obj n` — the PRESHEAF
     direction, big level to small. Its `res_tp` field is TOTAL in `n m`, and
     the embedding family a growing chain is made of cannot satisfy that: read
     contravariantly at `m > n` the embed is "keep the first coordinates", and
     `growContra_not_tp` below PROVES it is not a channel (the TP sum is `0` at
     the top source coordinate where the identity has `1`). So the concrete
     chain is stated in the COVARIANT mirror, `GradedChain` (`step n m :
     Mat (obj m) (obj n)`, trace preservation required on the ARROW REGION
     `n ≤ m` only, which is where the law lives anyway). `growChain` inhabits
     it and `growChain_isLaw` proves the law. The `GradedPresheaf`/`IsGradedLaw`
     pair stays in the file as the statement-level shape it was measured to be;
     nothing here claims the growing family inhabits it.

  3. THE CONCRETE CHAIN. `obj n = Fin (n+1)`, basis `List.finRange (n+1)`, and
     the restriction `growRes n m` is the basis EMBEDDING (the identity on the
     diagonal, the shift off it). `growTick n = growRes (n+1) n` is the embed
     tick. THE PRICED UNKNOWN, MEASURED: the `finRange`/`.val` induction is
     cheap here, not the 150-400 lines the plan priced — the lane's
     `sumL_map_ite` (`Cpm/Mat.lean:158`) already IS that induction, so
     `growRes_tp` is one collapse lemma (`grow_delta`) plus one `rw`, and the
     whole file is ~400 lines including the shapes and the honest prose.

  4. WHAT THE COLIMIT IS AT THIS GRAIN — `grow_chain_colimit_grain`, and
     nothing more. PROVED: the per-level approximants are finite and their
     basis is a basis (`growBasis_nodup`/`_complete`); every one-step tick and
     every longer arrow is a CHANNEL on the arrow region (`growRes_tp`,
     `growTick_tp`); the restriction family is FUNCTORIAL at the matrix level
     (`growRes_comp`: a two-step embed is the direct one) and at the action
     level (`growRes_action`), and the diagonal is the identity action
     (`growRes_self_action`) — that is the graded law for this family. The
     dimensions grow STRICTLY (`grow_dim_strict`, `grow_unbounded`), so the
     direct system's colimit object is not finite-dimensional: it is not an
     object of CPM(FdHilb), which is the W3 fence restated at the graded grain
     (INTERPRETATION from the growth theorems plus `Cpm/Fixpoint.lean`'s
     header; no statement below asserts a colimit object).

     NOT CLAIMED, and the reason: the ω-chain universal property of
     `Cpm/Colimit.lean` is LEG-FORCED precisely because the chain space there is
     constant and the colimit's own legs are the identity presentation
     (`cocone_unique`, `Cpm/Colimit.lean:164`). Over a growing chain the legs
     are embeddings and force nothing, so nothing here is a universal property,
     no cocone structure is built, and `cocone_factors` is NOT transported. A
     reader who wants a colimit universal property for growing spaces has to
     build the category of which the union is an object — that is the
     ind-completion, which is named-not-built.

  NAMED-NOT-BUILT: the ind-completion / Grothendieck construction; arbitrary
  diagram colimits; coequalizers; products in CPM (refuted in `Cpm/Colimit.lean`);
  a growing chain whose tick is a general channel rather than an isometry (there
  the `j`-fold Kraus index genuinely does not collapse, which is the case
  `GradedPresheaf`'s dependent `κ` is for — this file does not instantiate it).

  The falsifier is `notes/probes/falsify-graded.lean` (written first, committed
  first, 8ea6c03): the off-by-one embed is still TP but fails the identity law,
  and the contravariant read is not TP. The leg-forced-uniqueness arm of
  `notes/probes/falsify-colimit.lean` is cited, not rebuilt — it is exactly the
  claim this file refuses to transport.
-/
import Cpm.Colimit

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. The graded shapes, at statement level

The two directions of a graded family over ω. `GradedPresheaf` is the
contravariant (presheaf) direction with the total trace-preservation field the
plan measured; `GradedChain` is the covariant direction a growing family
actually inhabits, with trace preservation on the arrow region. Neither is a
`Presheaf` (`Cpm/Presheaf.lean:54`): the Kraus index is per-ARROW, because a
`j`-fold composite's index is a `j`-fold product in general. -/

/-- **A graded presheaf on ω**: level `n` has its own space and basis, and every
arrow `n ≤ m` has its OWN Kraus index `κ n m` and list. `res n m` is the
restriction `obj m → obj n`, and `res_tp` says every one of them is a channel.

MEASURED LIMIT, stated in the field's own terms: because `res_tp` is total in
`n m`, a family whose off-diagonal arrows are embeddings cannot inhabit this
structure — read at `m > n` the embedding is a projection, and
`growContra_not_tp` proves it is not TP. The growing family below is therefore
`GradedChain`. -/
structure GradedPresheaf where
  /-- The object family: a finite-dimensional space at each level. -/
  obj : Nat → Type
  /-- A basis enumeration at each level. -/
  basis : (n : Nat) → List (obj n)
  /-- Decidable equality at each level, for `matId`. -/
  decEq : (n : Nat) → DecidableEq (obj n)
  /-- The Kraus index of the arrow `n → m` — per ARROW, not per level. -/
  κ : Nat → Nat → Type
  /-- The Kraus list of the arrow `n → m`. -/
  κs : (n m : Nat) → List (κ n m)
  /-- The restriction channel `obj m → obj n`, as Kraus ops. -/
  res : (n m : Nat) → κ n m → Mat (obj n) (obj m)
  /-- Every restriction is trace-preserving. -/
  res_tp : ∀ (n m : Nat),
    @IsTP (κ n m) (obj m) (obj n) (basis n) (κs n m) (res n m) (decEq m)

/-- **The graded law** (functoriality of a graded presheaf), at the ACTION
level: the diagonal arrow is the identity channel, and a two-step restriction
is the composite of the one-step ones. Stated `∀ ρ` so that no equality of
Kraus indices is ever needed — the reason the dependent reindex stays cheap at
statement level. -/
def IsGradedLaw (P : GradedPresheaf) : Prop :=
  (∀ (n : Nat) (ρ : Mat (P.obj n) (P.obj n)),
      chanApply (P.basis n) (P.κs n n) (P.res n n) ρ = ρ)
    ∧ (∀ (n m k : Nat), n ≤ m → m ≤ k → ∀ (ρ : Mat (P.obj k) (P.obj k)),
      chanApply (P.basis k) (P.κs n k) (P.res n k) ρ
        = chanApply (P.basis m) (P.κs n m) (P.res n m)
            (chanApply (P.basis k) (P.κs m k) (P.res m k) ρ))

/-- **A graded chain on ω** — the COVARIANT mirror of `GradedPresheaf`: level
`n` has its own space and basis, every arrow `n ≤ m` has its own Kraus index,
and `step n m : obj n → obj m` is the arrow (rows target, so
`Mat (obj m) (obj n)`). Trace preservation is required on the ARROW REGION
only, which is the region the law quantifies over — and it is the region a
growing family's embeddings live on. -/
structure GradedChain where
  /-- The object family: a finite-dimensional space at each level. -/
  obj : Nat → Type
  /-- A basis enumeration at each level. -/
  basis : (n : Nat) → List (obj n)
  /-- Decidable equality at each level, for `matId`. -/
  decEq : (n : Nat) → DecidableEq (obj n)
  /-- The Kraus index of the arrow `n → m`. -/
  κ : Nat → Nat → Type
  /-- The Kraus list of the arrow `n → m`. -/
  κs : (n m : Nat) → List (κ n m)
  /-- The arrow `obj n → obj m`, as Kraus ops. -/
  step : (n m : Nat) → κ n m → Mat (obj m) (obj n)
  /-- Every arrow on the arrow region is trace-preserving. -/
  step_tp : ∀ (n m : Nat), n ≤ m →
    @IsTP (κ n m) (obj n) (obj m) (basis m) (κs n m) (step n m) (decEq n)

/-- **The graded chain law**, at the action level: the diagonal arrow is the
identity, and the arrow `n → k` is the arrow `n → m` followed by `m → k`. -/
def IsGradedChainLaw (G : GradedChain) : Prop :=
  (∀ (n : Nat) (ρ : Mat (G.obj n) (G.obj n)),
      chanApply (G.basis n) (G.κs n n) (G.step n n) ρ = ρ)
    ∧ (∀ (n m k : Nat), n ≤ m → m ≤ k → ∀ (ρ : Mat (G.obj n) (G.obj n)),
      chanApply (G.basis n) (G.κs n k) (G.step n k) ρ
        = chanApply (G.basis m) (G.κs m k) (G.step m k)
            (chanApply (G.basis n) (G.κs n m) (G.step n m) ρ))

/-! ## 2. The concrete growing levels and the embed

`obj n = Fin (n+1)`: level `n` is one dimension bigger than level `n-1`, so the
direct system's colimit cannot be finite-dimensional. The restriction is the
basis embedding, total in `n m` like a presheaf's `res` (no proof argument: the
arrow is a hypothesis of the law, `Cpm/Presheaf.lean`'s discipline). -/

/-- Level `n` of the growing chain: dimension `n+1`. -/
abbrev growObj (n : Nat) : Type := Fin (n+1)

/-- The basis enumeration at level `n`. -/
def growBasis (n : Nat) : List (growObj n) := List.finRange (n+1)

theorem growBasis_nodup (n : Nat) : (growBasis n).Nodup := List.nodup_finRange (n+1)

theorem growBasis_complete (n : Nat) : ∀ a : growObj n, a ∈ growBasis n :=
  fun a => List.mem_finRange a

/-- The restriction `obj m → obj n` as a matrix (rows target): the basis
embedding — the identity on the diagonal, the shift off it. Total in `n m`; it
is a CHANNEL only on the arrow region `m ≤ n` (`growRes_tp`). -/
def growRes (n m : Nat) : Mat (growObj n) (growObj m) :=
  fun a b => if a.val = b.val then C.one else C.zero

/-- The small index read at the big level: the witness the `finRange` sum
needs. It is where the `.val` comparison becomes a `Fin` equality, which is
what lets `sumL_map_ite` collapse the sum. -/
def growCast {n m : Nat} (h : m ≤ n) (b : growObj m) : growObj n := ⟨b.val, by omega⟩

theorem growCast_val {n m : Nat} (h : m ≤ n) (b : growObj m) : (growCast h b).val = b.val := rfl

/-- **One term of the TP sum, as a delta over the TARGET enumeration.** This is
the whole of the `finRange`/`.val` induction: once the condition is read as an
equality of `Fin`s, `sumL_map_ite` (`Cpm/Mat.lean:158`) is the induction the
plan priced. -/
theorem grow_delta {n m : Nat} (h : m ≤ n) (a : growObj n) (b b' : growObj m) :
    C.mul (C.conj (growRes n m a b)) (growRes n m a b')
      = if a = growCast h b then (if a.val = b'.val then C.one else C.zero) else C.zero := by
  simp only [growRes, growCast_val]
  by_cases h1 : a.val = b.val
  · rw [ite_eq_left h1, C.conj_one, C.one_mul,
      ite_eq_left (Fin.ext_iff.mpr (by rw [growCast_val]; exact h1))]
  · rw [ite_eq_right h1, C.conj_zero, C.zero_mul, ite_eq_right]
    intro hh
    exact h1 (by rw [← growCast_val (h := h) b]; exact Fin.ext_iff.mp hh)

/-- **The embed is a channel on the arrow region** — `embed_tp`: the restriction
`obj m → obj n` is trace-preserving whenever `m ≤ n`. The hypothesis is not
decoration: off the arrow region the same family is NOT TP
(`growContra_not_tp`). -/
theorem growRes_tp (n m : Nat) (h : m ≤ n) :
    IsTP (growBasis n) [()] (fun _ => growRes n m) := by
  simp only [IsTP]
  funext b b'
  simp only [tpSum, List.map_cons, List.map_nil, sumL_cons, sumL_nil, C.add_zero]
  rw [sumL_map_congr (l := growBasis n)
    (f := fun a => C.mul (C.conj (growRes n m a b)) (growRes n m a b'))
    (g := fun a => if a = growCast h b then (if a.val = b'.val then C.one else C.zero) else C.zero)
    (fun a _ => grow_delta h a b b')]
  rw [sumL_map_ite (growCast h b) (fun a => if a.val = b'.val then C.one else C.zero)
    (growBasis n) (growBasis_nodup n) (growBasis_complete n (growCast h b))]
  simp only [matId]
  by_cases h2 : b = b'
  · rw [ite_eq_left (by rw [growCast_val, h2]), ite_eq_left h2]
  · rw [ite_eq_right (fun hh => h2 (Fin.ext (by rw [← growCast_val]; exact hh))),
      ite_eq_right h2]

/-- **The two-step embed is the direct one** (matrix level): the restriction
family is functorial. Same `finRange` collapse, over the MIDDLE level. -/
theorem growRes_comp (n m k : Nat) (h1 : k ≤ m) (h2 : m ≤ n) :
    mcomp (growBasis m) (growRes n m) (growRes m k) = growRes n k := by
  funext a c
  simp only [mcomp, growRes]
  rw [sumL_map_congr (l := growBasis m)
    (f := fun b => C.mul (if a.val = b.val then C.one else C.zero)
      (if b.val = c.val then C.one else C.zero))
    (g := fun b => if b = growCast h1 c then (if a.val = b.val then C.one else C.zero) else C.zero)
    (fun b _ => by
      by_cases hb : b.val = c.val
      · rw [ite_eq_left hb, C.mul_one,
          ite_eq_left (Fin.ext_iff.mpr (by rw [growCast_val]; exact hb))]
      · rw [ite_eq_right hb, C.mul_zero, ite_eq_right]
        intro hh
        exact hb (by rw [← growCast_val (h := h1) c]; exact Fin.ext_iff.mp hh))]
  rw [sumL_map_ite (growCast h1 c) (fun b => if a.val = b.val then C.one else C.zero)
    (growBasis m) (growBasis_nodup m) (growBasis_complete m (growCast h1 c))]
  by_cases h : a.val = c.val
  · rw [ite_eq_left (by rw [growCast_val]; exact h), ite_eq_left h]
  · rw [ite_eq_right (fun hh => h (by rw [← growCast_val (h := h1) c]; exact hh)),
      ite_eq_right h]

/-- `chanApply` of a one-element Kraus list is the sandwich it presents. -/
theorem chanApply_singleton {κ α β : Type} (αs : List α) (K : κ → Mat β α) (i : κ)
    (ρ : Mat α α) : chanApply αs [i] K ρ = kSandwich αs (K i) ρ := by
  simp only [chanApply]
  exact msuml_singleton _

/-- The diagonal restriction IS the identity matrix (so its action is the
identity action). -/
theorem growRes_self (n : Nat) : growRes n n = matId (growObj n) := by
  funext a b
  simp only [growRes, matId]
  by_cases h : a = b
  · rw [ite_eq_left (Fin.ext_iff.mp h), ite_eq_left h]
  · rw [ite_eq_right (fun hh => h (Fin.ext hh)), ite_eq_right h]

/-- Sandwiching twice is sandwiching the composite: `mcomp_sandwich` restated in
the `kSandwich` vocabulary, so the action-level law rewrites syntactically. -/
theorem kSandwich_comp {α β γ : Type} (αs : List α) (βs : List β)
    (K : Mat β α) (L : Mat γ β) (X : Mat α α) :
    kSandwich βs L (kSandwich αs K X) = kSandwich αs (mcomp βs L K) X :=
  mcomp_sandwich αs βs K L X

/-- **The action-level two-step law**: applying the arrow `k → n` is applying
`k → m` and then `m → n`. -/
theorem growRes_action (n m k : Nat) (h1 : k ≤ m) (h2 : m ≤ n)
    (ρ : Mat (growObj k) (growObj k)) :
    chanApply (growBasis k) [()] (fun _ => growRes n k) ρ
      = chanApply (growBasis m) [()] (fun _ => growRes n m)
          (chanApply (growBasis k) [()] (fun _ => growRes m k) ρ) := by
  rw [chanApply_singleton, chanApply_singleton, chanApply_singleton]
  rw [kSandwich_comp (growBasis k) (growBasis m) (growRes m k) (growRes n m) ρ]
  rw [growRes_comp n m k h1 h2]

/-- **The action-level identity law**: the diagonal arrow acts as the identity. -/
theorem growRes_self_action (n : Nat) (ρ : Mat (growObj n) (growObj n)) :
    chanApply (growBasis n) [()] (fun _ => growRes n n) ρ = ρ := by
  have h : (fun _ => growRes n n) = idOps (growObj n) := by
    funext i
    rw [growRes_self]
    rfl
  rw [h]
  exact chanApply_idOps (growBasis n) (growBasis_nodup n) (growBasis_complete n) ρ

/-! ## 3. The concrete chain as a graded chain

The anti-fiat check: the general law is not a definitional wrapper — `growChain`
inhabits `GradedChain` and `growChain_isLaw` is a proof about the concrete
`Fin (n+1)` family. The tick is the one-step embed. -/

/-- **The growing chain over `Fin (n+1)`**, with the embed tick and a one-element
Kraus index on every arrow (an isometry is one Kraus op — so the index does NOT
grow here, which is the honest difference from a general-channel chain). -/
def growChain : GradedChain where
  obj := growObj
  basis := growBasis
  decEq := fun n => inferInstance
  κ := fun _ _ => Unit
  κs := fun _ _ => [()]
  step := fun n m _ => growRes m n
  step_tp := fun n m h => growRes_tp m n h

/-- **The concrete growing chain satisfies the graded law** — the per-level
approximant family with its restriction laws, proved, not assumed. -/
theorem growChain_isLaw : IsGradedChainLaw growChain :=
  ⟨fun n ρ => growRes_self_action n ρ,
   fun n m k h1 h2 ρ => growRes_action k m n h1 h2 ρ⟩

/-- The chain's one-step tick: level `n` embedded into level `n+1`. -/
def growTick (n : Nat) : Mat (growObj (n+1)) (growObj n) := growRes (n+1) n

/-- **The embed tick is a channel** (`embed_tp`): level `n`'s space embeds
isometrically into level `n+1`'s, so the tick is trace-preserving. -/
theorem growTick_tp (n : Nat) : IsTP (growBasis (n+1)) [()] (fun _ => growTick n) :=
  growRes_tp (n+1) n (Nat.le_succ n)

/-! ## 4. What the colimit is at this grain — and what it is not

The dimension grows strictly, so the direct system's colimit is not
finite-dimensional: it is not an object of CPM(FdHilb). That is the fence, and
it is why no universal property is stated here. -/

theorem grow_dim (n : Nat) : (growBasis n).length = n + 1 := by
  have key : ∀ k : Nat, (List.finRange k).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
        rw [List.finRange_succ]
        simp [ih]
  exact key (n+1)

/-- **The levels grow strictly**: every level is strictly smaller than the next,
so no single finite-dimensional space is the top of the system. -/
theorem grow_dim_strict (n : Nat) : (growBasis n).length < (growBasis (n+1)).length := by
  rw [grow_dim n, grow_dim (n+1)]
  omega

/-- **The dimensions are unbounded**: for every bound there is a level past it.
The colimit object, if it is the union, is therefore not finite-dimensional —
the reason this file states a graded family and NOT a colimit object. -/
theorem grow_unbounded (N : Nat) : ∃ n : Nat, N < (growBasis n).length := by
  refine ⟨N, ?_⟩
  rw [grow_dim N]
  omega

/-- **The contravariant read is NOT a channel**: the embed at `m > n`, read in
the presheaf direction (source `obj m`, target `obj n`), is the projection that
keeps the first coordinates, and its TP sum is `0` at the top source coordinate
where the identity has `1`. This is why `GradedPresheaf`'s total `res_tp` is not
the shape a growing embedding family inhabits, and why `GradedChain` exists. -/
theorem growContra_not_tp :
    ¬ IsTP (growBasis 0) [()] (fun _ => growRes 0 1) := by
  intro h
  have hentry := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩
  have hzero : tpSum (growBasis 0) [()] (fun _ => growRes 0 1)
      ⟨1, by omega⟩ ⟨1, by omega⟩ = C.zero := by
    simp [tpSum, growBasis, growRes, List.finRange, List.map_cons, List.map_nil,
      sumL_cons, sumL_nil, C.conj_zero, C.zero_mul, C.add_zero]
  have hone : matId (growObj 1) ⟨1, by omega⟩ ⟨1, by omega⟩ = C.one := by
    simp [matId]
  rw [hzero, hone] at hentry
  exact one_ne_zero_C hentry.symm

/-- **`grow_chain_colimit_grain`** — what this unit proves about the growing
chain, as one compiled statement: the levels and their bases are a basis; every
one-step tick is a channel; the restriction family is functorial at the matrix
level and satisfies the graded law at the action level; and the dimensions grow
strictly. There is NO universal property in this conjunction, deliberately — see
the file header's point 4 and `cpm-check`'s falsifier. -/
theorem grow_chain_colimit_grain :
    (∀ n : Nat, (growBasis n).Nodup)
      ∧ (∀ (n : Nat) (a : growObj n), a ∈ growBasis n)
      ∧ (∀ n : Nat, IsTP (growBasis (n+1)) [()] (fun _ => growTick n))
      ∧ (∀ (n m k : Nat), k ≤ m → m ≤ n →
          mcomp (growBasis m) (growRes n m) (growRes m k) = growRes n k)
      ∧ IsGradedChainLaw growChain
      ∧ (∀ n : Nat, (growBasis n).length = n + 1)
      ∧ (∀ n : Nat, (growBasis n).length < (growBasis (n+1)).length) :=
  ⟨growBasis_nodup,
   growBasis_complete,
   growTick_tp,
   growRes_comp,
   growChain_isLaw,
   grow_dim,
   grow_dim_strict⟩
