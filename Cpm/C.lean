/-
  Cpm/C.lean — the scalar field: ℂ over ℚ, hand-rolled.

  Pure core Lean 4.35.0 has no `Complex` and no `ring`/`norm_num` tactic, so the
  field of scalars is built here as a pair of `Rat`s with the usual operations,
  and every identity below is a manual proof over `Rat`'s own lemmas.

  Axiom note (MEASURED, `#print axioms Rat.add_assoc`): core `Rat`'s algebra
  lemmas are proved with `simp` and carry `Classical.choice`. Every theorem
  about these scalars therefore inherits it, so this lane's axiom allowlist is
  the standard three — see `scripts/cpm-check.sh` rule 4 and `PLAN.md` §5.
-/

set_option linter.unusedSimpArgs false

structure C where
  re : Rat
  im : Rat
deriving Repr, DecidableEq

namespace C

/-- `(-a) * (-b) = a * b`, which core `Rat` does not state. -/
theorem rat_neg_mul_neg (a b : Rat) : -a * -b = a * b := by
  rw [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg]

/-- `a * (b * c) = b * (a * c)`, which core `Rat` does not state; with
`Rat.mul_assoc` and `Rat.mul_comm` it is the reordering set the scalar laws
need (core has no `ring`). -/
theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm a b]

def add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩

def mul (z w : C) : C :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def neg (z : C) : C := ⟨-z.re, -z.im⟩

def sub (z w : C) : C := ⟨z.re - w.re, z.im - w.im⟩

def conj (z : C) : C := ⟨z.re, -z.im⟩

def zero : C := ⟨0, 0⟩

def one : C := ⟨1, 0⟩

/-- The imaginary unit, `i² = -1`. -/
def ii : C := ⟨0, 1⟩

/-- A rational embedded as a real scalar. -/
def ofRat (q : Rat) : C := ⟨q, 0⟩

/-- `|z|² = re² + im²`, the real number `conj z * z` is. -/
def normSq (z : C) : Rat := z.re * z.re + z.im * z.im

/-- A complex number that is a non-negative real — the form every
positive-semidefinite quantity in this lane takes. -/
def IsNonneg (z : C) : Prop := z.im = 0 ∧ 0 ≤ z.re

/-- Core Lean 4.35 has no `ring` tactic. The scalar laws below all reduce to
`Rat` polynomial identities, which this closes by unfolding the operations,
distributing products over sums, and reordering with the commutative and
associative laws. -/
macro "rat_ring" : tactic =>
  `(tactic| simp [add, mul, neg, sub, conj, zero, one, ii, ofRat, normSq,
      rat_neg_mul_neg, rat_mul_left_comm, Rat.sub_eq_add_neg, Rat.add_mul,
      Rat.mul_add, Rat.neg_add, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg,
      Rat.add_assoc, Rat.add_comm, Rat.add_left_comm, Rat.add_zero, Rat.zero_add,
      Rat.add_neg_cancel, Rat.mul_assoc, Rat.mul_comm, Rat.mul_one, Rat.one_mul,
      Rat.mul_zero, Rat.zero_mul, Rat.neg_zero, Rat.sub_self])

theorem ext {z w : C} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z
  cases w
  simp_all

/-! ## The field laws -/

theorem add_comm (z w : C) : add z w = add w z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  rat_ring

theorem add_assoc (z w u : C) : add (add z w) u = add z (add w u) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨e, f⟩ := u
  rat_ring

theorem add_zero (z : C) : add z zero = z := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem zero_add (z : C) : add zero z = z := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem add_left_comm (z w u : C) : add z (add w u) = add w (add z u) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨e, f⟩ := u
  rat_ring

theorem mul_comm (z w : C) : mul z w = mul w z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  rat_ring

theorem mul_assoc (z w u : C) : mul (mul z w) u = mul z (mul w u) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨e, f⟩ := u
  rat_ring

theorem mul_left_comm (z w u : C) : mul z (mul w u) = mul w (mul z u) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨e, f⟩ := u
  rat_ring

theorem mul_one (z : C) : mul z one = z := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem one_mul (z : C) : mul one z = z := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem mul_zero (z : C) : mul z zero = zero := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem zero_mul (z : C) : mul zero z = zero := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem mul_add (z w u : C) : mul z (add w u) = add (mul z w) (mul z u) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨e, f⟩ := u
  rat_ring

theorem add_mul (z w u : C) : mul (add z w) u = add (mul z u) (mul w u) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨e, f⟩ := u
  rat_ring

theorem neg_add (z w : C) : neg (add z w) = add (neg z) (neg w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  rat_ring

theorem neg_neg (z : C) : neg (neg z) = z := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem neg_mul (z w : C) : mul (neg z) w = neg (mul z w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  rat_ring

theorem mul_neg (z w : C) : mul z (neg w) = neg (mul z w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  rat_ring

theorem neg_zero : neg zero = zero := by
  rat_ring

theorem sub_eq_add_neg (z w : C) : sub z w = add z (neg w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  rat_ring

theorem add_neg_cancel (z : C) : add z (neg z) = zero := by
  obtain ⟨a, b⟩ := z
  rat_ring

/-! ## Conjugation

`conj` is the involution `re - im`; it is a ring homomorphism (so `conj_mul`
holds with no reordering) and the dagger's scalar part. -/

theorem conj_conj (z : C) : conj (conj z) = z := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem conj_mul (z w : C) : conj (mul z w) = mul (conj z) (conj w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  rat_ring

theorem conj_add (z w : C) : conj (add z w) = add (conj z) (conj w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  rat_ring

theorem conj_neg (z : C) : conj (neg z) = neg (conj z) := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem conj_zero : conj zero = zero := by
  rat_ring

theorem conj_one : conj one = one := by
  rat_ring

/-! ## Positivity

`conj z * z` is the non-negative real `|z|²`; this is the only order fact the
stage-1 theorems (`psd_kron`, `psd_trace_nonneg`) need from the scalars. -/

theorem mul_self_nonneg (q : Rat) : 0 ≤ q * q := by
  rcases Rat.le_total (a := 0) (b := q) with h | h
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -q := by
      have h3 := Rat.neg_le_neg h
      rwa [Rat.neg_zero] at h3
    have h4 : 0 ≤ -q * -q := Rat.mul_nonneg h2 h2
    rwa [rat_neg_mul_neg] at h4

theorem normSq_nonneg (z : C) : 0 ≤ normSq z := by
  obtain ⟨a, b⟩ := z
  exact Rat.add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)

theorem conj_mul_self (z : C) : mul (conj z) z = ⟨normSq z, 0⟩ := by
  obtain ⟨a, b⟩ := z
  rat_ring

theorem isNonneg_add {z w : C} (hz : IsNonneg z) (hw : IsNonneg w) :
    IsNonneg (add z w) := by
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hw1, hw2⟩ := hw
  exact ⟨by simp [add, hz1, hw1, Rat.zero_add], Rat.add_nonneg hz2 hw2⟩

theorem isNonneg_zero : IsNonneg zero := by
  exact ⟨rfl, Rat.le_refl⟩

end C
