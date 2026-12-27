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
  dsimp [score]
  ring

/-- The score difference at fixed split size, after setting z = ε. -/
theorem score_difference (H δ ε z : ℤ) :
    (2*δ*ε-H*ε^2) - (2*δ*z-H*z^2) =
    (z-ε)*(H*(z+ε)-2*δ) := by ring

/-- Candidate z=ε is attained by an integer t in [0,s]. This includes
    boundary splits and does not require s>1. -/
theorem balanced_split_feasible (h k s : ℤ)
    (_hh : 1 ≤ h) (hk : h ≤ k) (hgap : k-h ≤ 1) (hs : 1 ≤ s) :
    let ε := (h+k+s)%2
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ s ∧ 2*(h+t)-(h+k+s) = ε := by
  dsimp
  let ε := (h+k+s)%2
  let δ := k-h
  have he : 0 ≤ ε ∧ ε ≤ 1 := by dsimp [ε]; omega
  have hd : 0 ≤ δ ∧ δ ≤ 1 := by dsimp [δ]; omega
  have hpar : (s+ε+δ)%2 = 0 := by dsimp [ε,δ]; omega
  have hsum : ε+δ ≤ s := by
    by_cases h : 2 ≤ s
    · omega
    · have hs1 : s=1 := by omega
      omega
  let t := (s+ε+δ)/2
  have ht : 2*t=s+ε+δ := by dsimp [t]; omega
  exact ⟨t, by omega, by omega, by dsimp [δ] at ht; omega⟩

/-- Strict imbalance comparison and exact tie condition for all allowed H.
    H=h+k, δ=k−h, ε=m mod 2; z is any parity-compatible integer. -/
theorem imbalance_gap (H δ ε z : ℤ)
    (hH : 2 ≤ H) (hd : 0 ≤ δ ∧ δ ≤ 1)
    (he : 0 ≤ ε ∧ ε ≤ 1) (hpar : z%2 = ε) :
    0 ≤ (z-ε)*(H*(z+ε)-2*δ) ∧
    ((z-ε)*(H*(z+ε)-2*δ) = 0 ↔
      z=ε ∨ (z = -ε ∧ δ=0)) := by
  by_cases hz : z = ε
  · subst z
    simp
  have hCases : z > ε ∨ z < ε := by omega
  rcases hCases with hgt|hlt
  · have hplus : 2 ≤ z+ε := by omega
    have hm := mul_nonneg (show 0 ≤ H-2 by omega) (show 0 ≤ z+ε by omega)
    have hp : 0 < H*(z+ε)-2*δ := by nlinarith
    have hx : 0 < z-ε := by omega
    have hp' := mul_pos hx hp
    constructor
    · exact le_of_lt hp'
    · constructor
      · intro heq
        linarith
      · intro h
        rcases h with h|⟨h,_⟩ <;> omega
  · have hzsum : z+ε ≤ 0 := by omega
    have hmul : H*(z+ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hzsum
    have hb : H*(z+ε)-2*δ ≤ 0 := by linarith
    constructor
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) hb
    · constructor
      · intro hzero
        have hb0 : H*(z+ε)-2*δ=0 := by
          rcases mul_eq_zero.mp hzero with h|h
          · omega
          · exact h
        have hd0 : δ=0 := by omega
        have hprod : H*(z+ε)=0 := by omega
        have hsum : z+ε=0 := by
          rcases mul_eq_zero.mp hprod with h|h
          · omega
          · exact h
        exact Or.inr ⟨by omega, hd0⟩
      · intro h
        rcases h with h|⟨h,hh⟩
        · contradiction
        · rw [h,hh]
          ring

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
  dsimp
  obtain ⟨t₀,ht₀,ht₀s,hz₀⟩ := balanced_split_feasible h k s hh hk hgap hs
  refine ⟨t₀,ht₀,ht₀s,hz₀,?_⟩
  intro t _ _
  let m := h+k+s
  let ε := m%2
  let z := 2*(h+t)-m
  have he : 0 ≤ ε ∧ ε ≤ 1 := by dsimp [ε]; omega
  have hzpar : z%2=ε := by dsimp [z,ε]; omega
  have hb := imbalance_gap (h+k) (k-h) ε z (by omega) ⟨by omega,hgap⟩ he hzpar
  have hp₀ := score_polynomial h k s t₀
  have hp := score_polynomial h k s t
  dsimp only at hp₀ hp
  rw [hz₀] at hp₀
  have hdiff : score h k s t₀-score h k s t =
      (z-ε)*((h+k)*(z+ε)-2*(k-h)) := by
    rw [hp₀,hp]
    dsimp [z,ε,m]
    ring
  constructor
  · omega
  · constructor
    · intro heq
      have hz : (z-ε)*((h+k)*(z+ε)-2*(k-h))=0 := by omega
      rcases (hb.2.mp hz) with h|⟨h,hh⟩
      · exact Or.inl h
      · exact Or.inr ⟨h,by omega⟩
    · intro hTie
      have hx : z=ε ∨ (z= -ε ∧ k-h=0) := by
        rcases hTie with hEq|⟨hEq,hEqual⟩
        · exact Or.inl hEq
        · exact Or.inr ⟨hEq,by omega⟩
      have hz := hb.2.mpr hx
      omega

/-- Section 5 split-size comparison for m=3r+1, cross-multiplied exact.
    Denominators M-s positive; common factor 4 omitted. -/
theorem split_3r1 (r ε : ℤ) (hr : 1 ≤ r)
    (he : 0 ≤ ε ∧ ε ≤ 1) :
    (r^2-(ε+1)^2)*(2*r+1) <
    ((r+1)^2-ε^2)*(2*r+2) := by
  rcases he with ⟨h0,h1⟩
  have hcases : ε=0 ∨ ε=1 := by omega
  rcases hcases with h|h <;> subst ε <;> nlinarith [sq_nonneg r, mul_self_nonneg r]

/-- Section 5 split-size comparison for m=3r+2, cross-multiplied exact,
    equality iff r=ε=1. -/
theorem split_3r2 (r ε : ℤ) (hr : 1 ≤ r)
    (he : 0 ≤ ε ∧ ε ≤ 1) :
    (r^2-ε^2)*(2*r+2) ≤ ((r+1)^2-(ε+1)^2)*(2*r+3) ∧
    ((r^2-ε^2)*(2*r+2) = ((r+1)^2-(ε+1)^2)*(2*r+3) ↔ r=1 ∧ ε=1) := by
  have hcases : ε=0 ∨ ε=1 := by omega
  rcases hcases with h|h
  · subst ε
    have hs : (r^2-0^2)*(2*r+2) < ((r+1)^2-(0+1)^2)*(2*r+3) := by
      nlinarith [sq_nonneg r]
    exact ⟨le_of_lt hs, by omega⟩
  · subst ε
    by_cases hr1 : r=1
    · subst r
      norm_num
    · have hrr : 2 ≤ r := by omega
      have hs : (r^2-1^2)*(2*r+2) < ((r+1)^2-(1+1)^2)*(2*r+3) := by
        nlinarith [sq_nonneg r]
      exact ⟨le_of_lt hs, by omega⟩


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
  dsimp
  have he : m%2=0 ∨ m%2=1 := by omega
  have hA : 2*((m+1)/2) = m+m%2 := by omega
  have hB : 2*(m/2) = m-m%2 := by omega
  have hpq : (m - m/3) / 2 + ((m + 1) / 2 - (m - m/3) / 2) =
      (m+1)/2 := by omega
  have hqr : m-m/3-(m-m/3)/2+m/3-((m+1)/2-(m-m/3)/2) = m/2 := by omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [hpq,hqr]
  have hprod := congrArg₂ (· * ·) hA hB
  rcases he with h|h
  · rw [h] at hprod
    have heq : 4*(((m+1)/2)*(m/2)) = m*m := by nlinarith
    omega
  · rw [h] at hprod
    have heq : 4*(((m+1)/2)*(m/2)) = m*m-1 := by nlinarith
    omega

/-- Section 4: strict scalar attachment penalty bound under the exact stated
    numerical inequalities. Does not assert the determinant/core inequality. -/
theorem candidate_penalty_bound (m r u P : ℝ)
    (hm : 4 ≤ m) (hr : 0 ≤ r) (hrm : 3*r ≤ m)
    (_hu : 0 ≤ u ∧ u ≤ r) (hP : m*(m-1)/4 ≤ P) :
    u*(r-u)/(m+1-r) ≤ r^2/(4*(m+1-r)) ∧
    r^2/(4*(m+1-r)) ≤ m/24 ∧ m/24 < P/(m+1) := by
  have hd : 0 < m+1-r := by linarith
  have hm1 : 0 < m+1 := by linarith
  have hr2 : 9*r^2 ≤ m^2 := by
    have hx := mul_nonneg (show 0 ≤ m-3*r by linarith) (show 0 ≤ m+3*r by linarith)
    nlinarith
  have hh : 0 ≤ (m-3*r)*m := mul_nonneg (by linarith) (by linarith)
  refine ⟨?_,?_,?_⟩
  · apply (div_le_div_iff₀ hd (by positivity : 0 < 4*(m+1-r))).2
    have ht : 0 ≤ (r-2*u)^2 := sq_nonneg _
    have hq : 4*(u*(r-u)) ≤ r^2 := by nlinarith
    have hx := mul_le_mul_of_nonneg_right hq (le_of_lt hd)
    nlinarith
  · apply (div_le_div_iff₀ (by positivity : 0 < 4*(m+1-r)) (by norm_num : (0:ℝ)<24)).2
    nlinarith
  · apply (div_lt_div_iff₀ (by norm_num : (0:ℝ)<24) hm1).2
    have hm4 := mul_nonneg (show 0 ≤ m-4 by linarith) (show 0 ≤ m by linarith)
    nlinarith


/-- The actual real bracket in equation (split) of the paper. -/
noncomputable def bracket (h k s t : ℤ) : ℝ :=
    ((h:ℝ)+t)*((k:ℝ)+s-t) - (t:ℝ)*((s:ℝ)-t)/((h:ℝ)+k+1)

/-- The integer score equals the bracket multiplied by a strictly positive
    scale on the domain of the attachment problem. -/
theorem score_eq_scaled_bracket (h k s t : ℤ)
    (hh : 1 ≤ h) (hk : h ≤ k) :
    (score h k s t : ℝ) = 4*((h:ℝ)+k+1)*bracket h k s t := by
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hkr : (h:ℝ) ≤ k := by exact_mod_cast hk
  have hD : (h:ℝ)+k+1 ≠ 0 := by linarith
  unfold score bracket
  push_cast
  field_simp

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
  dsimp
  obtain ⟨t₀,ht₀,ht₀s,hz₀,hmax⟩ := fixed_split_maximum h k s hh hk hgap hs
  refine ⟨t₀,ht₀,ht₀s,hz₀,?_⟩
  intro t ht hts
  obtain ⟨h_le,h_eq⟩ := hmax t ht hts
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hkr : (h:ℝ) ≤ k := by exact_mod_cast hk
  have hD : 0 < 4*((h:ℝ)+k+1) := by linarith
  have Hle : (score h k s t:ℝ) ≤ (score h k s t₀:ℝ) := by exact_mod_cast h_le
  rw [score_eq_scaled_bracket h k s t hh hk, score_eq_scaled_bracket h k s t₀ hh hk] at Hle
  constructor
  · exact le_of_mul_le_mul_left Hle hD
  · constructor
    · intro hTie
      have hEqR : (score h k s t:ℝ) = (score h k s t₀:ℝ) := by
        rw [score_eq_scaled_bracket h k s t hh hk,score_eq_scaled_bracket h k s t₀ hh hk,hTie]
      exact h_eq.mp (by exact_mod_cast hEqR)
    · intro hz
      have hEq := h_eq.mpr hz
      have hEqR : (score h k s t:ℝ) = (score h k s t₀:ℝ) := by exact_mod_cast hEq
      rw [score_eq_scaled_bracket h k s t hh hk,score_eq_scaled_bracket h k s t₀ hh hk] at hEqR
      exact mul_left_cancel₀ (ne_of_gt hD) hEqR

#print axioms score_polynomial
#print axioms score_difference
#print axioms balanced_split_feasible
#print axioms imbalance_gap
#print axioms fixed_split_maximum
#print axioms split_3r1
#print axioms split_3r2
#print axioms candidate_attachment
#print axioms candidate_penalty_bound
#print axioms score_eq_scaled_bracket
#print axioms bracket_fixed_split_maximum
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
  rw [SimpleGraph.degree_eq_sum_if_adj, Fintype.sum_sum_type]
  simp [coveredHost,degX,ind]

omit [DecidableEq V] in
theorem degree_core (H : SimpleGraph V) (A : V → Prop)
    [DecidableRel H.Adj] [DecidablePred A] (v : V) :
    ((coveredHost H A).degree (.inr v) : ℝ) = (H.degree v : ℝ)+1 := by
  rw [SimpleGraph.degree_eq_sum_if_adj, Fintype.sum_sum_type]
  rw [SimpleGraph.degree_eq_sum_if_adj (G := H) (R := ℝ)]
  simp only [Fintype.sum_bool, adj_core_x, adj_core_y, adj_core_core]
  by_cases h : A v <;> simp [h] <;> ring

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
  ext i j
  cases i <;> cases j
  all_goals simp [keepX, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix_apply, top, row, shifted, ind, degree_x, degree_core,
    Matrix.one_apply, Matrix.diagonal_apply]
  split <;> simp_all <;> ring

theorem shifted_posDef (H : SimpleGraph V) [DecidableRel H.Adj] :
    (shifted H).PosDef := by
  exact Matrix.PosDef.one.add_posSemidef (H.posSemidef_lapMatrix ℝ)

/-- Exact Schur-complement identity for the graph-derived cofactor. This
    does not assert the matrix-tree theorem counting spanning trees. -/
theorem covered_cofactor_det (H : SimpleGraph V) (A : V → Prop)
    [DecidableRel H.Adj] [DecidablePred A] :
    (((coveredHost H A).lapMatrix ℝ).submatrix keepX keepX).det =
      (shifted H).det *
      (degX A - ((row A) * (shifted H)⁻¹ * (row A)ᵀ) () ()) := by
  rw [covered_cofactor_blocks]
  let : Invertible (shifted H) := (shifted_posDef H).isUnit.invertible
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
  rw [Matrix.det_unique (n := Unit)]
  simp [top, Matrix.neg_mul, Matrix.mul_neg]

#print axioms degree_x
#print axioms degree_core
#print axioms covered_cofactor_blocks
#print axioms shifted_posDef
#print axioms covered_cofactor_det

end Q47
