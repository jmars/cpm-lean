/-
  Cpm/Denote.lean — THE TYPE→OBJECT TABLE, AS DATA (W1/C1).

  THE CLAIM THIS FILE CARRIES, exactly: each type former of the care calculus has
  an OBJECT of the lane's CPM, and the record below is the table of them.

  * unit ↦ `Unit` (`Fin 1`), the trivial object;
  * content ↦ a bare two-element space, NO classical structure;
  * knower ↦ the SAME space WITH a chosen basis — the duplicable sort, whose copy
    is the landed CHANNEL `copy_tp` (`Cpm/Classical.lean`);
  * tensor ↦ the Kronecker PAIR `A × B`, whose two marginals are TP channels
    (`marginal1_tp`/`marginal2_tp`), whose pair map is a channel (`pair_tp`) and
    whose two triangle laws hold at the classical grain (`pair_triangle_left`/
    `pair_triangle_right`);
  * arrow ↦ the Choi CARRIER's index `obj U × obj T` (`Cpm/Exponential.lean`'s
    `homCarrier α β = Mat (β × α) (β × α)`), an object on which the channels are
    POINTS (`homPoint_isSumSq`) and which carries NO channel-level evaluation
    (`eval_not_tp`, `currying_not_tp`);
  * the guarded stream ↦ the lane's `growChain`, a covariant ω-chain whose
    SOLUTION OBJECT is the levelwise colimit (`growColimChain`,
    `growCocone_unique`, `Cpm/GrowColim.lean`). It is a field of the record and
    NOT an object of CPM: the union is not one, and the ind-completion is not
    built. The calculus's guarded formers `▷` and `fix` are the PRESHEAF side
    (`Cpm/Shift.lean`, `Cpm/Fixpoint.lean`), not object formers, which is why
    they are not in `Typ` at all.

  THE RECORD IS DATA. `Denote` has no soundness field and no property: its fields
  are a function, two presentations of the objects' bases, a marking and a chain.
  Everything true about it is a THEOREM citing a landed name (`denote_sound` and
  the six `denote_*` citations below), never a field. Two measured consequences,
  both of which a reader should hold on to:

  * a record literal with a field MISSING does not typecheck — MEASURED, the
    compiler's own words for omitting `classical` are
    `error: Fields missing: 'classical'`. The table cannot be half-filled.
  * a record with WRONG fields typechecks anyway (`junkDenote`, whose marking
    calls every sort duplicable, and `record_is_data_only` measures that its
    marking is NOT the canonical one). So the record being inhabited is not
    evidence about the lane; `denote_sound`'s citations are, and reading the
    table as a semantics is reading a second, wrong record.

  THE HONEST SCOPE — what the type-object story closing does NOT buy. Every TYPE
  FORMER now denotes an object with the right structure, and every structural
  operation the calculus uses at those types (tensor, copy at the knower, discard
  at the weak sort, marginal projections) is a CHANNEL. What does NOT exist: any
  DENOTATION OF DERIVATIONS. There is no functor from the calculus's terms to
  channels, no soundness theorem identifying a term with a channel, and no
  identification of a calculus type with a lane object beyond this table. The
  count-level bridge is landed and says so itself (`Bridge.lean`'s
  `serialization_meets`: the INDEX is shared, the OBJECTS are not; "reading this
  equality as a denotation is INTERPRETATION and is deferred"), and the paper's
  own fence repeats it (paper/paper.md:340 — "Nothing in the file is a functor
  between the two systems"; paper/paper.md:24 — "the denotation bridge compares
  counts and nothing more"). The object-level denotation bridge STAYS OPEN.

  A LOCATOR CORRECTION, so a later unit does not inherit it: the brief cites "the
  paper's §3.6 fence" for this. MEASURED — `paper/paper.md`'s OWN §3.6 is "the sl2
  rung" (paper.md:374) and fences nothing of the kind; what fences the bridge is
  §3.4's fence (paper.md:340) and the abstract's sentence (paper.md:24). §3.6 of
  the SIBLING paper [PS] (*Conservation as Grammar*) is the open problem this
  whole lane answers, cited as [PS] §3.6 at paper.md:74-79.
-/
import Cpm.Classical
import Cpm.Exponential
import Cpm.GrowColim

set_option linter.unusedSimpArgs false

/-! ## 1. The calculus's type formers, as the paper's finitary table reads them -/

/-- The TYPE FORMERS the care calculus uses at the finite grain: the unit, the
two sorts that differ in their CLASSICAL STRUCTURE rather than in their space
(`content` carries a bare space, `knower` a space with a chosen basis), the
tensor, and the linear arrow. The guarded formers `▷` and `fix` are deliberately
NOT here: they are the PRESHEAF side (the lane's `Cpm/Shift.lean`,
`Cpm/Fixpoint.lean`), not objects of CPM — the stream is the record's `guarded`
field, below. -/
inductive Typ where
  /-- the trivial object `⊤`. -/
  | unit
  /-- a content sort: a bare space, NO classical structure. -/
  | content
  /-- the duplicable (knower) sort: the SAME space as `content`, WITH a chosen
  basis — the classical structure is the difference, and it is the whole point. -/
  | knower
  /-- the tensor `A ⊗ B`. -/
  | prod (T U : Typ)
  /-- the linear arrow `A ⟿ B`. -/
  | hom (T U : Typ)

/-- **The object a type former denotes.** `Unit` for the unit; the two-element
basis for both `content` and `knower`; the Kronecker PAIR for the tensor; and,
for the arrow, the INDEX of the Choi carrier `homCarrier` — the lane's objects
are index types, so the arrow's object is spelled as the carrier's basis
`obj U × obj T` (`Exponential.lean`'s `homCarrier α β = Mat (β × α) (β × α)`). -/
def obj : Typ → Type
  | Typ.unit => Unit
  | Typ.content => Bool
  | Typ.knower => Bool
  | Typ.prod T U => obj T × obj U
  | Typ.hom T U => obj U × obj T

/-- The basis each object arrives with — the left component of "the objects that
CARRY a basis" (`Cpm/Classical.lean`'s sector). The arrow's is the carrier's. -/
def basis : (T : Typ) → List (obj T)
  | Typ.unit => [()]
  | Typ.content => bitAs
  | Typ.knower => bitAs
  | Typ.prod T U => kronElems (basis T) (basis U)
  | Typ.hom T U => kronElems (basis U) (basis T)

theorem basis_unit : basis Typ.unit = [()] := rfl

theorem basis_content : basis Typ.content = bitAs := rfl

theorem basis_knower : basis Typ.knower = bitAs := rfl

theorem basis_prod (T U : Typ) :
    basis (Typ.prod T U) = kronElems (basis T) (basis U) := rfl

theorem basis_hom (T U : Typ) :
    basis (Typ.hom T U) = kronElems (basis U) (basis T) := rfl

/-- Decidable equality at each object — the requirement `matId` and the sector's
`IsTP` put on an index type, carried by the record as DATA. -/
def decEqObj : (T : Typ) → DecidableEq (obj T)
  | Typ.unit => inferInstanceAs (DecidableEq Unit)
  | Typ.content => inferInstanceAs (DecidableEq Bool)
  | Typ.knower => inferInstanceAs (DecidableEq Bool)
  | Typ.prod T U =>
      letI := decEqObj T
      letI := decEqObj U
      inferInstanceAs (DecidableEq (obj T × obj U))
  | Typ.hom T U =>
      letI := decEqObj T
      letI := decEqObj U
      inferInstanceAs (DecidableEq (obj U × obj T))

/-- **Which sorts are DUPLICABLE** — the marking, as data: the classical sector
is where a copy exists (`copy_tp`), and it is closed under the tensor
(`pairCopy_tp`). This is a marker, not a theorem: nothing is proved from it, and
`record_is_data_only` below measures that. -/
def classical : Typ → Bool
  | Typ.unit => false
  | Typ.content => false
  | Typ.knower => true
  | Typ.prod T U => classical T && classical U
  | Typ.hom _ _ => false

/-! ## 2. The record: DATA ONLY -/

/-- **`Denote` — the type→object table, as DATA.** It has no soundness field and
no property: its fields are a function, two presentations of the objects' bases,
a marking and the guarded stream's chain. Everything true about it is a theorem
in the lane (`denote_sound`, below) citing a landed name, never a field: a
record with a missing field is a COMPILE ERROR (the compiler's own message is
quoted in this file's header), and a record with wrong fields typechecks
(`record_is_data_only`) — which is exactly what "data-only" costs and why the
table must not be read as a semantics. -/
structure Denote where
  /-- the type former → object function. -/
  obj : Typ → Type
  /-- the basis each object arrives with. -/
  basis : (T : Typ) → List (obj T)
  /-- decidable equality at each object. -/
  decEq : (T : Typ) → DecidableEq (obj T)
  /-- the duplicable sorts. -/
  classical : Typ → Bool
  /-- the guarded stream: a covariant ω-chain, `Cpm/Graded.lean`'s `growChain` in
  the canonical record. NOT an object of CPM — the chain's solution object is
  `Cpm/GrowColim.lean`'s levelwise colimit (`growColimChain`,
  `growCocone_unique`), and the union is not an object of CPM (the
  ind-completion is not built). -/
  guarded : GradedChain

/-- **The canonical record**: every field is the named object of the lane. -/
def denote : Denote where
  obj := obj
  basis := basis
  decEq := decEqObj
  classical := classical
  guarded := growChain

/-! ## 3. The fields are landed OBJECTS — the citations, as theorems -/

/-- **The unit**: the record's unit object is the trivial one, `⊤` = `Unit` =
`Fin 1`. -/
theorem denote_unit : denote.obj Typ.unit = Unit := rfl

/-- **The tensor**: the record's tensor object is the Kronecker PAIR
(`Cpm/Classical.lean`'s `A ⊗ B`), definitionally — the product whose marginal
projections are TP channels (`marginal1_tp`, `marginal2_tp`) and whose two
triangle laws hold at the classical grain (`pair_triangle_left/right`). -/
theorem denote_tensor (T U : Typ) :
    denote.obj (Typ.prod T U) = (denote.obj T × denote.obj U) := rfl

/-- **The arrow**: the record's arrow object IS the Choi carrier's index. The
carrier is `Exponential.lean`'s `homCarrier α β = Mat (β × α) (β × α)`, and the
record's `obj (hom T U) = obj U × obj T` is its basis — so the equation is
definitional at the general form, and the carrier's points are the channels'
Choi matrices (`homPoint_isSumSq`). The arrow's object EXISTS and carries no
evaluation: `eval_not_tp` / `currying_not_tp` (`Cpm/Exponential.lean`). -/
theorem denote_arrow (T U : Typ) :
    homCarrier (denote.obj T) (denote.obj U)
      = Mat (denote.obj (Typ.hom T U)) (denote.obj (Typ.hom T U)) := rfl

/-- **The knower**: the duplicable sort is MARKED classical, and the mark is a
theorem's worth of content, not a naming: the classical sector's copy
(`Cpm/Classical.lean`'s `copy_tp`) is a CHANNEL on that object. -/
theorem denote_knower_classical : denote.classical Typ.knower = true := rfl

/-- **The knower's copy is a channel** — the landed `copy_tp`, applied at the
record's own basis (`basis knower = bitAs`, `basis_unit`/`basis_knower` above). -/
theorem denote_knower_copy :
    IsTP (kronElems (denote.basis Typ.knower) (denote.basis Typ.knower))
      (denote.basis Typ.knower) (copyOps (α := Bool)) :=
  copy_tp

/-- **A content sort is NOT classical** — the table's falsifier-shaped field.
Were it classical, a copy would be a channel at that object and the no-cloning
content of `copy_ne_tensor_square` (the copy is not the tensor diagonal) would
be false at the lane's grain. The marking and the theorem agree because the
copy's existence is the marking's whole content. -/
theorem denote_content_not_classical : denote.classical Typ.content = false := rfl

/-- **The tensor of two knowers is classical, and its copy is a channel**: the
marking is closed under the tensor and the closure is CITED — `pairCopy_tp`
(`Cpm/Classical.lean` §6.5), the pair object's copy. This is the table's one
structural claim, and it is B2's, not this file's. -/
theorem denote_prod_copy_tp :
    denote.classical (Typ.prod Typ.knower Typ.knower) = true
      ∧ IsTP (kronElems (denote.basis (Typ.prod Typ.knower Typ.knower))
                (denote.basis (Typ.prod Typ.knower Typ.knower)))
          (kronElems (denote.basis Typ.knower) (denote.basis Typ.knower))
          (fun p : Bool × Bool =>
            kron (copyOps (α := Bool) p.1) (copyOps (α := Bool) p.2)) :=
  ⟨rfl, pairCopy_tp⟩

/-- **The guarded stream is the lane's `growChain`, with its graded law** — the
citation, not a re-proof (`growChain_isLaw`, `Cpm/Graded.lean`). The chain is NOT
an object of CPM: its solution object is the levelwise colimit
(`growColimChain`, `growCocone_factors`/`growCocone_unique`,
`Cpm/GrowColim.lean`), and the union is not an object of the category. -/
theorem denote_guarded_stream :
    denote.guarded = growChain ∧ IsGradedChainLaw denote.guarded :=
  ⟨rfl, growChain_isLaw⟩

/-! ## 4. `denote_sound` — the honest statement of what the table IS

The record is a table of OBJECTS. This theorem says exactly that and no more:
each field is an inhabitant of the lane (an object, a channel, a marked sort, a
chain), every one of them LANDED and cited by name. It says nothing about terms:
no derivation is interpreted, and there is no functor from the calculus to CPM. -/
theorem denote_sound :
    (denote.obj Typ.unit = Unit)
      ∧ (∀ T U : Typ, denote.obj (Typ.prod T U) = (denote.obj T × denote.obj U))
      ∧ (∀ T U : Typ, homCarrier (denote.obj T) (denote.obj U)
          = Mat (denote.obj (Typ.hom T U)) (denote.obj (Typ.hom T U)))
      ∧ (denote.classical Typ.knower = true)
      ∧ IsTP (kronElems (denote.basis Typ.knower) (denote.basis Typ.knower))
          (denote.basis Typ.knower) (copyOps (α := Bool))
      ∧ (denote.classical Typ.content = false)
      ∧ (denote.classical (Typ.prod Typ.knower Typ.knower) = true)
      ∧ IsTP (kronElems (denote.basis (Typ.prod Typ.knower Typ.knower))
                (denote.basis (Typ.prod Typ.knower Typ.knower)))
          (kronElems (denote.basis Typ.knower) (denote.basis Typ.knower))
          (fun p : Bool × Bool =>
            kron (copyOps (α := Bool) p.1) (copyOps (α := Bool) p.2))
      ∧ (denote.guarded = growChain ∧ IsGradedChainLaw denote.guarded) :=
  ⟨denote_unit, denote_tensor, denote_arrow, denote_knower_classical,
    denote_knower_copy, denote_content_not_classical, denote_prod_copy_tp.1,
    denote_prod_copy_tp.2, denote_guarded_stream⟩

/-! ## 5. The record is DATA, measured

The falsifier's structural arm: a second record value typechecks, and its
marking DISAGREES with the canonical one. So nothing about the lane follows from
`Denote` being inhabited — the content is `denote_sound`'s citations, and a
reader who treats the table as a semantics is reading a second, wrong record. -/

/-- A record with the canonical objects but a marking that calls EVERY sort
duplicable — typechecks, because `Denote` is data. -/
def junkDenote : Denote where
  obj := obj
  basis := basis
  decEq := decEqObj
  classical := fun _ => true
  guarded := growChain

/-- **REFUTED: the record forces nothing.** The junk record's marking disagrees
with the canonical one at the content sort, so the two are different values of
the same structure — "the table is inhabited" is not evidence about the lane. -/
theorem record_is_data_only : junkDenote.classical ≠ denote.classical := by
  intro h
  have hcontent : true = false := congrFun h Typ.content
  exact absurd hcontent (by decide)
