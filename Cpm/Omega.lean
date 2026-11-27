/-
  Cpm/Omega.lean — ω, the index category of stage 3: the ordered naturals.

  ω is the poset of naturals read as a category: the objects are `Nat`, a
  morphism `n ⟶ m` is the proof `n ≤ m`, and composition is transitivity.
  Because a morphism IS a proof of a proposition, every category law below is
  `rfl` (MEASURED: `Nat.le_trans h (Nat.le_refl m)` reduces to `h`), and that
  is why a presheaf (`Cpm/Presheaf.lean`) carries NO proof arguments in its
  restriction maps: `res : (n m : Nat) → ...` is total and the arrows are
  supplied only as hypotheses. Nothing downstream therefore needs a
  `proof_irrel`/`HEq` rewrite, which is what keeps `▷` and the naturality
  squares honest and cheap.

  The SHIFT on indices is the successor `σ n = n + 1` — "one tick later". It
  is a functor: it preserves identities and composition (`omega_shift_id`,
  `omega_shift_comp`, collected as `omega_shift_functor`), and it maps arrows
  by `omega_shift_le`.

  No limits and no colimits are used here: every stage-3 construction is
  levelwise, and `PLAN.md` §6 records which limits each one actually needs
  (none — the ω-colimit is stage 4's, and it lives in the presheaf category,
  not in CPM).
-/

/-- The objects of ω: the naturals. -/
abbrev Omega := Nat

/-- A morphism `n ⟶ m` of ω: the inequality `n ≤ m`, read as a proof. -/
def OmegaHom (n m : Nat) : Prop := n ≤ m

/-- The identity arrow of ω. -/
theorem omega_id (n : Nat) : OmegaHom n n := Nat.le_refl n

/-- Composition of ω's arrows: transitivity. -/
theorem omega_comp {n m k : Nat} (h : OmegaHom n m) (g : OmegaHom m k) : OmegaHom n k :=
  Nat.le_trans h g

/-- Left identity of ω's composition. -/
theorem omega_id_left {n m : Nat} (h : OmegaHom n m) :
    omega_comp (omega_id n) h = h := rfl

/-- Right identity of ω's composition. -/
theorem omega_id_right {n m : Nat} (h : OmegaHom n m) :
    omega_comp h (omega_id m) = h := rfl

/-- Associativity of ω's composition. -/
theorem omega_comp_assoc {n m k l : Nat} (h₁ : OmegaHom n m) (h₂ : OmegaHom m k)
    (h₃ : OmegaHom k l) :
    omega_comp (omega_comp h₁ h₂) h₃ = omega_comp h₁ (omega_comp h₂ h₃) := rfl

/-- The one-step arrow `n ≤ n + 1`: the tick that a tower consumes. -/
theorem omega_tick (n : Nat) : OmegaHom n (n + 1) := Nat.le_succ n

/-- The shift on ω's objects: `σ n = n + 1`, "one tick later". -/
def omegaShift (n : Nat) : Nat := n + 1

/-- The shift on ω's arrows: `n ≤ m` implies `σ n ≤ σ m`. -/
theorem omega_shift_le {n m : Nat} (h : OmegaHom n m) : OmegaHom (omegaShift n) (omegaShift m) :=
  Nat.succ_le_succ h

/-- The shifted arrow is the same arrow one tick later — both directions, which
is what `▷`'s functoriality needs to be a statement about `≤` rather than about
a chosen proof. -/
theorem omega_shift_le_iff {n m : Nat} : OmegaHom (omegaShift n) (omegaShift m) ↔ OmegaHom n m :=
  ⟨Nat.le_of_succ_le_succ, Nat.succ_le_succ⟩

/-- The shift preserves identities. -/
theorem omega_shift_id (n : Nat) : omega_shift_le (omega_id n) = omega_id (omegaShift n) := rfl

/-- The shift preserves composition. -/
theorem omega_shift_comp {n m k : Nat} (h : OmegaHom n m) (g : OmegaHom m k) :
    omega_shift_le (omega_comp h g) = omega_comp (omega_shift_le h) (omega_shift_le g) := rfl

/-- **`omega_shift_functor`** — `σ` is a functor on ω: it respects identities and
composition. This is the index-level half of `shift_functor`
(`Cpm/Shift.lean`), where the same three facts are lifted to presheaves and
natural transformations. -/
theorem omega_shift_functor (n : Nat) :
    (omega_shift_le (omega_id n) = omega_id (omegaShift n))
      ∧ (∀ {m k : Nat} (h : OmegaHom n m) (g : OmegaHom m k),
          omega_shift_le (omega_comp h g)
            = omega_comp (omega_shift_le h) (omega_shift_le g)) :=
  ⟨omega_shift_id n, fun h g => omega_shift_comp h g⟩

/-- The shift is injective on objects — needed nowhere yet, stated because the
`ω`-colimit of stage 4 will ask it. -/
theorem omegaShift_injective {n m : Nat} (h : omegaShift n = omegaShift m) : n = m :=
  Nat.succ.inj h
