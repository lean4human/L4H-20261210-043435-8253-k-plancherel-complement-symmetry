import Mathlib

open scoped BigOperators

/-- Index i records the multiplicity of parts of size i + 1. -/
abbrev LinussonOzdemir.Reduced (k : ℕ) : Type :=
  (i : Fin k) → Fin (k - i.val)

def LinussonOzdemir.complement {k : ℕ} (m : LinussonOzdemir.Reduced k) :
    LinussonOzdemir.Reduced k :=
  fun i => ⟨k - (i.val + 1) - (m i).val, by
    have hi := i.isLt
    omega⟩

def LinussonOzdemir.rows {k : ℕ} (m : Fin k → ℕ) : List ℕ :=
  (List.ofFn (fun i : Fin k => List.replicate (m i) (i.val + 1))).reverse.flatten

def LinussonOzdemir.rowAt (rows : List ℕ) (i : ℕ) : ℕ :=
  (rows[i]?).getD 0

/-- The core c(λ) in §2.2, with rows listed from longest to shortest.
    With row length r, the left shift is the least s for which at most
    k - r already placed rows extend past column s. -/
def LinussonOzdemir.coreRows (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rows =>
      let above := LinussonOzdemir.coreRows k rows
      (r + LinussonOzdemir.rowAt above (k - r)) :: above

/-- Row j of p(c(λ)ᵗ) counts cells with hook length at most k in column j of c(λ). -/
def LinussonOzdemir.conjugateRow (k : ℕ) (core : List ℕ) (j : ℕ) : ℕ :=
  let height := (core.filter (fun r => decide (j < r))).length
  ((Finset.range height).filter (fun i =>
    LinussonOzdemir.rowAt core i - j + (height - (i + 1)) ≤ k)).card

/-- Adding in column c creates a part of size c + 1. -/
def LinussonOzdemir.addInColumn {k : ℕ} (m : Fin k → ℕ) (c : Fin k) : Fin k → ℕ :=
  fun i =>
    if i = c then m i + 1 else if i.val + 1 = c.val then m i - 1 else m i

/-- Definition 2.3 after fixing the added column. The first condition ensures
    the one-box inclusion, and the second checks inclusion of the k-conjugates. -/
def LinussonOzdemir.weakColumn {k : ℕ} (m : Fin k → ℕ) (c : Fin k) : Prop :=
  (c.val = 0 ∨ ∃ i : Fin k, i.val + 1 = c.val ∧ 0 < m i) ∧
    (let old := LinussonOzdemir.coreRows k (LinussonOzdemir.rows m)
     let new := LinussonOzdemir.coreRows k
       (LinussonOzdemir.rows (LinussonOzdemir.addInColumn m c))
     ∀ j : ℕ, LinussonOzdemir.conjugateRow k old j ≤ LinussonOzdemir.conjugateRow k new j)

def LinussonOzdemir.raisingPairs (k : ℕ) (rows : List ℕ) :
    Finset (Fin rows.length × Fin rows.length) :=
  Finset.univ.filter (fun ij =>
    ij.1.val < ij.2.val ∧ ij.2.val - ij.1.val ≤ k - LinussonOzdemir.rowAt rows ij.1.val)

def LinussonOzdemir.raisedRow (rows : List ℕ)
    (A : Finset (Fin rows.length × Fin rows.length)) (i : Fin rows.length) : ℤ :=
  (LinussonOzdemir.rowAt rows i.val : ℤ) +
    ((A.filter (fun ij => ij.1 = i)).card : ℤ) -
    ((A.filter (fun ij => ij.2 = i)).card : ℤ)

def LinussonOzdemir.invFactorial (d : ℤ) : ℚ :=
  if d < 0 then 0 else ((Nat.factorial d.toNat : ℕ) : ℚ)⁻¹

/-- The squarefree coefficient in (3) and (9), divided by the size factorial. -/
def LinussonOzdemir.coefficient (k : ℕ) (rows : List ℕ) : ℚ :=
  ∑ A ∈ (LinussonOzdemir.raisingPairs k rows).powerset,
    (-1 : ℚ) ^ A.card *
      ∏ i : Fin rows.length, LinussonOzdemir.invFactorial (LinussonOzdemir.raisedRow rows A i)

/-- Equation (16) pushed forward by the rectangle reduction of §3.3. -/
noncomputable def LinussonOzdemir.transition {k : ℕ}
    (x y : LinussonOzdemir.Reduced k) : ℝ := by
  classical
  let m : Fin k → ℕ := fun i => (x i).val
  let p : ℚ := ∑ c : Fin k,
    let raw := LinussonOzdemir.addInColumn m c
    if LinussonOzdemir.weakColumn m c ∧
        (∀ i : Fin k, raw i % (k - i.val) = (y i).val) then
      LinussonOzdemir.coefficient k (LinussonOzdemir.rows raw) /
        LinussonOzdemir.coefficient k (LinussonOzdemir.rows m)
    else 0
  exact (p : ℝ)

def LinussonOzdemir.stationary {k : ℕ} (π : LinussonOzdemir.Reduced k → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ (∑ x, π x) = 1 ∧
    (∀ y, (∑ x, π x * LinussonOzdemir.transition x y) = π y)

/-- Linusson and Özdemir, Conjecture 1, for the projected finite chain. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ π : LinussonOzdemir.Reduced k → ℝ,
    LinussonOzdemir.stationary π →
      ∀ x, π x = π (LinussonOzdemir.complement x)
