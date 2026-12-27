module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Q47

/-- Four times D times the attachment bracket (integer-scaled exact score).
    This is the expression after the paper's determinant reduction. -/
def score (h k s t : ℤ) : ℤ :=
  4*(h+k+1)*(h+t)*(k+s-t)-4*t*(s-t)

/-- Section 5 polynomial reduction with z = 2(h+t)-m. -/
theorem score_polynomial (h k s t : ℤ) :
    let m := h+k+s
    let D := h+k+1
    let δ := k-h
    let z := 2*(h+t)-m
    score h k s t =
      D*m^2-s^2+δ^2+2*δ*z-(h+k)*z^2 := by
  sorry

/-- The score difference at fixed split size, after setting z = ε. -/
theorem score_difference (H δ ε z : ℤ) :
    (2*δ*ε-H*ε^2) - (2*δ*z-H*z^2) =
    (z-ε)*(H*(z+ε)-2*δ) := by
  sorry

/-- Candidate z=ε is attained by an integer t in [0,s]. This includes
    boundary splits and does not require s>1. -/
theorem balanced_split_feasible (h k s : ℤ)
    (_hh : 1 ≤ h) (hk : h ≤ k) (hgap : k-h ≤ 1) (hs : 1 ≤ s) :
    let ε := (h+k+s)%2
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ s ∧ 2*(h+t)-(h+k+s) = ε := by
  sorry

/-- Strict imbalance comparison and exact tie condition for all allowed H.
    H=h+k, δ=k−h, ε=m mod 2; z is any parity-compatible integer. -/
theorem imbalance_gap (H δ ε z : ℤ)
    (hH : 2 ≤ H) (hd : 0 ≤ δ ∧ δ ≤ 1)
    (he : 0 ≤ ε ∧ ε ≤ 1) (hpar : z%2 = ε) :
    0 ≤ (z-ε)*(H*(z+ε)-2*δ) ∧
    ((z-ε)*(H*(z+ε)-2*δ) = 0 ↔
      z=ε ∨ (z = -ε ∧ δ=0)) := by
  sorry

/-- All-t fixed split optimization (not just a parity score surrogate). -/
theorem fixed_split_maximum (h k s : ℤ)
    (hh : 1 ≤ h) (hk : h ≤ k) (hgap : k-h ≤ 1) (hs : 1 ≤ s) :
    let m := h+k+s
    let ε := m%2
    ∃ t₀ : ℤ, 0 ≤ t₀ ∧ t₀ ≤ s ∧
      2*(h+t₀)-m = ε ∧
      ∀ t : ℤ, 0 ≤ t → t ≤ s →
        score h k s t ≤ score h k s t₀ ∧
        (score h k s t = score h k s t₀ ↔
          2*(h+t)-m=ε ∨ (2*(h+t)-m= -ε ∧ k=h)) := by
  sorry

/-- Section 5 split-size comparison for m=3r+1, cross-multiplied exact.
    Denominators M-s positive; common factor 4 omitted. -/
theorem split_3r1 (r ε : ℤ) (hr : 1 ≤ r)
    (he : 0 ≤ ε ∧ ε ≤ 1) :
    (r^2-(ε+1)^2)*(2*r+1) <
    ((r+1)^2-ε^2)*(2*r+2) := by
  sorry

/-- Section 5 split-size comparison for m=3r+2, cross-multiplied exact,
    equality iff r=ε=1. -/
theorem split_3r2 (r ε : ℤ) (hr : 1 ≤ r)
    (he : 0 ≤ ε ∧ ε ≤ 1) :
    (r^2-ε^2)*(2*r+2) ≤ ((r+1)^2-(ε+1)^2)*(2*r+3) ∧
    ((r^2-ε^2)*(2*r+2) = ((r+1)^2-(ε+1)^2)*(2*r+3) ↔ r=1 ∧ ε=1) := by
  sorry

/-- The precise theorem's candidate p,q,r,u, defined using integer floors.
    It is valid for every integer core order m≥4. -/
theorem candidate_attachment (m : ℤ) (hm : 4 ≤ m) :
    let r := m/3
    let p := (m-r)/2
    let q := m-r-p
    let u := (m+1)/2-p
    1 ≤ r ∧ 1 ≤ p ∧ p ≤ q ∧ q-p ≤ 1 ∧
      0 ≤ u ∧ u ≤ r ∧
      2*u-r = m%2+(q-p) ∧
      (p+u)*(q+r-u) = (m*m)/4 := by
  sorry

/-- Section 4: strict scalar attachment penalty bound under the exact stated
    numerical inequalities. Does not assert the determinant/core inequality. -/
theorem candidate_penalty_bound (m r u P : ℝ)
    (hm : 4 ≤ m) (hr : 0 ≤ r) (hrm : 3*r ≤ m)
    (_hu : 0 ≤ u ∧ u ≤ r) (hP : m*(m-1)/4 ≤ P) :
    u*(r-u)/(m+1-r) ≤ r^2/(4*(m+1-r)) ∧
    r^2/(4*(m+1-r)) ≤ m/24 ∧ m/24 < P/(m+1) := by
  sorry

/-- The actual real bracket in equation (split) of the paper. -/
noncomputable def bracket (h k s t : ℤ) : ℝ :=
    ((h:ℝ)+t)*((k:ℝ)+s-t) - (t:ℝ)*((s:ℝ)-t)/((h:ℝ)+k+1)

/-- The integer score equals the bracket multiplied by a strictly positive
    scale on the domain of the attachment problem. -/
theorem score_eq_scaled_bracket (h k s t : ℤ)
    (hh : 1 ≤ h) (hk : h ≤ k) :
    (score h k s t : ℝ) = 4*((h:ℝ)+k+1)*bracket h k s t := by
  sorry

/-- Exact fixed-s optimizer for the actual bracket, including all ties. -/
theorem bracket_fixed_split_maximum (h k s : ℤ)
    (hh : 1 ≤ h) (hk : h ≤ k) (hgap : k-h ≤ 1) (hs : 1 ≤ s) :
    let m := h+k+s
    let ε := m%2
    ∃ t₀ : ℤ, 0 ≤ t₀ ∧ t₀ ≤ s ∧
      2*(h+t₀)-m = ε ∧
      ∀ t : ℤ, 0 ≤ t → t ≤ s →
        bracket h k s t ≤ bracket h k s t₀ ∧
        (bracket h k s t = bracket h k s t₀ ↔
          2*(h+t)-m=ε ∨ (2*(h+t)-m= -ε ∧ k=h)) := by
  sorry

end Q47

namespace Q47
open Matrix BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Exact covered host: left endpoints x=true and y=false are nonadjacent;
    every core vertex is attached to exactly one endpoint according to A.
    This is the covered-case graph in manuscript Section 3. -/
def coveredHost (H : SimpleGraph V) (A : V → Prop) : SimpleGraph (Bool ⊕ V) where
  Adj
    | .inl _, .inl _ => False
    | .inl b, .inr v => if b then A v else ¬A v
    | .inr v, .inl b => if b then A v else ¬A v
    | .inr u, .inr v => H.Adj u v
  symm := by
    constructor
    intro a b hab
    cases a <;> cases b
    · exact hab
    · exact hab
    · exact hab
    · exact H.adj_symm hab
  loopless := by
    constructor
    intro a
    cases a
    · exact fun h => h
    · exact fun h => H.irrefl h

instance coveredDecidable (H : SimpleGraph V) (A : V → Prop)
    [DecidableRel H.Adj] [DecidablePred A] : DecidableRel (coveredHost H A).Adj := by
  intro a b
  cases a <;> cases b
  · exact inferInstanceAs (Decidable False)
  · rename_i b v
    cases b
    · change Decidable (¬A v); infer_instance
    · change Decidable (A v); infer_instance
  · rename_i v b
    cases b
    · change Decidable (¬A v); infer_instance
    · change Decidable (A v); infer_instance
  · exact inferInstanceAs (Decidable (H.Adj _ _))

/-- x and y are encoded as Boolean endpoints, and this injection deletes y. -/
def keepX : Unit ⊕ V → Bool ⊕ V
  | .inl _ => .inl true
  | .inr v => .inr v

noncomputable def ind (A : V → Prop) [DecidablePred A] (v : V) : ℝ :=
  if A v then 1 else 0

noncomputable def degX (A : V → Prop) [DecidablePred A] : ℝ :=
    ∑ v, ind A v

omit [Fintype V] [DecidableEq V] in
@[simp] theorem adj_ends (H : SimpleGraph V) (A : V → Prop) (b c : Bool) :
    ¬ (coveredHost H A).Adj (.inl b) (.inl c) := by
  intro h
  exact h

omit [Fintype V] [DecidableEq V] in
@[simp] theorem adj_x_core (H : SimpleGraph V) (A : V → Prop) (v : V) :
    (coveredHost H A).Adj (.inl true) (.inr v) ↔ A v := Iff.rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem adj_core_x (H : SimpleGraph V) (A : V → Prop) (v : V) :
    (coveredHost H A).Adj (.inr v) (.inl true) ↔ A v := Iff.rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem adj_core_core (H : SimpleGraph V) (A : V → Prop) (v w : V) :
    (coveredHost H A).Adj (.inr v) (.inr w) ↔ H.Adj v w := Iff.rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem adj_core_y (H : SimpleGraph V) (A : V → Prop) (v : V) :
    (coveredHost H A).Adj (.inr v) (.inl false) ↔ ¬A v := Iff.rfl

omit [DecidableEq V] in
theorem degree_x (H : SimpleGraph V) (A : V → Prop)
    [DecidableRel H.Adj] [DecidablePred A] :
    ((coveredHost H A).degree (.inl true) : ℝ) = degX A := by
  sorry

omit [DecidableEq V] in
theorem degree_core (H : SimpleGraph V) (A : V → Prop)
    [DecidableRel H.Adj] [DecidablePred A] (v : V) :
    ((coveredHost H A).degree (.inr v) : ℝ) = (H.degree v : ℝ)+1 := by
  sorry

noncomputable def shifted (H : SimpleGraph V) [DecidableRel H.Adj] : Matrix V V ℝ :=
  1 + H.lapMatrix ℝ

noncomputable def row (A : V → Prop) [DecidablePred A] : Matrix Unit V ℝ :=
  fun _ v => ind A v

noncomputable def top (A : V → Prop) [DecidablePred A] : Matrix Unit Unit ℝ :=
  fun _ _ => degX A

/-- The actual principal Laplacian cofactor deleting y retains every
    original degree; core block is I+L_H, not the induced Laplacian. -/
theorem covered_cofactor_blocks (H : SimpleGraph V) (A : V → Prop)
    [DecidableRel H.Adj] [DecidablePred A] :
    ((coveredHost H A).lapMatrix ℝ).submatrix keepX keepX =
    Matrix.fromBlocks (top A) (-row A) (-(row A)ᵀ) (shifted H) := by
  sorry

theorem shifted_posDef (H : SimpleGraph V) [DecidableRel H.Adj] :
    (shifted H).PosDef := by
  sorry

/-- Exact Schur-complement identity for the graph-derived cofactor. This
    does not assert the matrix-tree theorem counting spanning trees. -/
theorem covered_cofactor_det (H : SimpleGraph V) (A : V → Prop)
    [DecidableRel H.Adj] [DecidablePred A] :
    (((coveredHost H A).lapMatrix ℝ).submatrix keepX keepX).det =
      (shifted H).det *
      (degX A - ((row A) * (shifted H)⁻¹ * (row A)ᵀ) () ()) := by
  sorry


end Q47
