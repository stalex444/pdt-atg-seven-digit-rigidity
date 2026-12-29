module
public import Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Seven
open Finset

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
/-- One column of the homogenised degree-six digit evaluation. -/
structure W where
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  w4 : ℕ
  w5 : ℕ
  w6 : ℕ

def val (z : W) (w : ℕ) :=
  (w % 2) * z.w0 + (w / 2 % 2) * z.w1 + (w / 4 % 2) * z.w2 + (w / 8 % 2) * z.w3 + (w / 16 % 2) * z.w4 + (w / 32 % 2) * z.w5 + (w / 64 % 2) * z.w6
def col0 (a b c d : ℕ) : W :=
  ⟨c^6,
   a*c^5,
   a^2*c^4,
   a^3*c^3,
   a^4*c^2,
   a^5*c,
   a^6⟩
def col1 (a b c d : ℕ) : W :=
  ⟨6*c^5*d,
   5*a*c^4*d + b*c^5,
   4*a^2*c^3*d + 2*a*b*c^4,
   3*a^3*c^2*d + 3*a^2*b*c^3,
   2*a^4*c*d + 4*a^3*b*c^2,
   a^5*d + 5*a^4*b*c,
   6*a^5*b⟩
def col2 (a b c d : ℕ) : W :=
  ⟨15*c^4*d^2,
   10*a*c^3*d^2 + 5*b*c^4*d,
   6*a^2*c^2*d^2 + 8*a*b*c^3*d + b^2*c^4,
   3*a^3*c*d^2 + 9*a^2*b*c^2*d + 3*a*b^2*c^3,
   a^4*d^2 + 8*a^3*b*c*d + 6*a^2*b^2*c^2,
   5*a^4*b*d + 10*a^3*b^2*c,
   15*a^4*b^2⟩
def col3 (a b c d : ℕ) : W :=
  ⟨20*c^3*d^3,
   10*a*c^2*d^3 + 10*b*c^3*d^2,
   4*a^2*c*d^3 + 12*a*b*c^2*d^2 + 4*b^2*c^3*d,
   a^3*d^3 + 9*a^2*b*c*d^2 + 9*a*b^2*c^2*d + b^3*c^3,
   4*a^3*b*d^2 + 12*a^2*b^2*c*d + 4*a*b^3*c^2,
   10*a^3*b^2*d + 10*a^2*b^3*c,
   20*a^3*b^3⟩
def col4 (a b c d : ℕ) : W :=
  ⟨15*c^2*d^4,
   5*a*c*d^4 + 10*b*c^2*d^3,
   a^2*d^4 + 8*a*b*c*d^3 + 6*b^2*c^2*d^2,
   3*a^2*b*d^3 + 9*a*b^2*c*d^2 + 3*b^3*c^2*d,
   6*a^2*b^2*d^2 + 8*a*b^3*c*d + b^4*c^2,
   10*a^2*b^3*d + 5*a*b^4*c,
   15*a^2*b^4⟩
def col5 (a b c d : ℕ) : W :=
  ⟨6*c*d^5,
   a*d^5 + 5*b*c*d^4,
   2*a*b*d^4 + 4*b^2*c*d^3,
   3*a*b^2*d^3 + 3*b^3*c*d^2,
   4*a*b^3*d^2 + 2*b^4*c*d,
   5*a*b^4*d + b^5*c,
   6*a*b^5⟩
def col6 (a b c d : ℕ) : W :=
  ⟨d^6,
   b*d^5,
   b^2*d^4,
   b^3*d^3,
   b^4*d^2,
   b^5*d,
   b^6⟩

/-- Compare all coefficients after parametrising the interval by a positive y. -/
def less (a b c d i j : ℕ) : Bool :=
  decide (val (col0 a b c d) i ≤ val (col0 a b c d) j) &&
  decide (val (col1 a b c d) i ≤ val (col1 a b c d) j) &&
  decide (val (col2 a b c d) i ≤ val (col2 a b c d) j) &&
  decide (val (col3 a b c d) i ≤ val (col3 a b c d) j) &&
  decide (val (col4 a b c d) i ≤ val (col4 a b c d) j) &&
  decide (val (col5 a b c d) i ≤ val (col5 a b c d) j) &&
  decide (val (col6 a b c d) i < val (col6 a b c d) j)

noncomputable def expand (a b c d i : ℕ) (y : ℝ) : ℝ :=
  ↑(val (col0 a b c d) i) * y^0 + ↑(val (col1 a b c d) i) * y^1 + ↑(val (col2 a b c d) i) * y^2 + ↑(val (col3 a b c d) i) * y^3 + ↑(val (col4 a b c d) i) * y^4 + ↑(val (col5 a b c d) i) * y^5 + ↑(val (col6 a b c d) i) * y^6

theorem expand_eq (a b c d i : ℕ) (y : ℝ) (h : (c : ℝ) + d*y ≠ 0) :
    expand a b c d i y =
      read (((a : ℝ) + b*y)/(c + d*y)) i * (c+d*y)^6 := by
  simp only [expand, val, read, col0, col1, col2, col3, col4, col5, col6]
  push_cast
  field_simp; ring

theorem less_sound (a b c d i j : ℕ) (y : ℝ) (hy : 0 < y)
    (hc : 0 < (c : ℝ) + d*y) (h : less a b c d i j = true) :
    read (((a : ℝ) + b*y)/(c + d*y)) i < read (((a : ℝ) + b*y)/(c + d*y)) j := by
  simp only [less, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  have cmp : expand a b c d i y < expand a b c d j y := by
    unfold expand
    have g0 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h0 : (val (col0 a b c d) i : ℝ) ≤ _) (show 0 ≤ y^0 by positivity)
    have g1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1 : (val (col1 a b c d) i : ℝ) ≤ _) (show 0 ≤ y^1 by positivity)
    have g2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2 : (val (col2 a b c d) i : ℝ) ≤ _) (show 0 ≤ y^2 by positivity)
    have g3 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h3 : (val (col3 a b c d) i : ℝ) ≤ _) (show 0 ≤ y^3 by positivity)
    have g4 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h4 : (val (col4 a b c d) i : ℝ) ≤ _) (show 0 ≤ y^4 by positivity)
    have g5 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h5 : (val (col5 a b c d) i : ℝ) ≤ _) (show 0 ≤ y^5 by positivity)
    have g6 := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h6 : (val (col6 a b c d) i : ℝ) < _) (show 0 < y^6 by positivity)
    linarith only [g0,g1,g2,g3,g4,g5,g6]
  rw [expand_eq _ _ _ _ _ _ hc.ne', expand_eq _ _ _ _ _ _ hc.ne'] at cmp
  exact lt_of_mul_lt_mul_right cmp (by positivity)

def Zone (a b c d : ℕ) (x : ℝ) : Prop :=
  ∃ y : ℝ, 0 < y ∧ 0 < (c : ℝ) + d*y ∧ x = (a + b*y)/(c + d*y)

theorem interval {a b : ℕ} {x : ℝ} (lo : (a : ℝ) < x * 10000)
    (hi : x * 10000 < b) : Zone a b 10000 10000 x := by
  let y := (x*10000-a)/(b-x*10000)
  have hb : 0 < (b : ℝ) - x*10000 := by linarith
  have hy : 0 < y := div_pos (by linarith) hb
  refine ⟨y, hy, by positivity, ?_⟩
  apply (eq_div_iff (by positivity)).mpr
  push_cast
  have he : y * (b-x*10000) = x*10000-a := div_mul_cancel₀ _ hb.ne'
  linarith

theorem high {x : ℝ} (hx : 19999 < x*10000) : Zone 1 19999 0 10000 x := by
  have hp : 0 < x*10000-19999 := by linarith
  refine ⟨1/(x*10000-19999), by positivity, by positivity, ?_⟩
  apply (eq_div_iff (by positivity)).mpr
  push_cast
  field_simp; ring

end Seven
