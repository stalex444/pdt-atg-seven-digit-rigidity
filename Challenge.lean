module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Inverse identification of two real bases from seven binary digits

A word is a natural number between 0 and 127. Giving an observer its
value in one base induces a partition. Taking the equivalence closure of
equality in either reading gives the finest partition recoverable by each
observer. We count its blocks. There is no distribution on the words.

The inverse problem ranges over all real bases greater than one. The
six-place obstruction and the attainable lower end of the spectrum are
part of the result. The last four statements give arithmetic consequences
and isolate the two simultaneous modular collisions at six places.
-/

@[expose] public section
namespace Seven

/-- Value of the seven low binary digits in base x, units digit first.
Leading zeroes allow the same formula at every length up to seven. -/
noncomputable def read (x : ℝ) (w : ℕ) : ℝ :=
  ↑(w % 2) + ↑(w / 2 % 2) * x + ↑(w / 4 % 2) * x^2 +
  ↑(w / 8 % 2) * x^3 + ↑(w / 16 % 2) * x^4 +
  ↑(w / 32 % 2) * x^5 + ↑(w / 64 % 2) * x^6

/-- A link joins two allowed words whenever either observer reads them identically. -/
def link (m : ℕ) (a b : ℝ) (i j : ℕ) : Prop :=
  i < m ∧ j < m ∧ (read a i = read a j ∨ read b i = read b j)

/-- Number of components on the first m binary words. The quotient identifies
exactly the equivalence closure of links. Only allowed words are counted.
For n binary places use m = 2^n, with n at most seven. -/
noncomputable def common (m : ℕ) (a b : ℝ) : ℕ := by
  classical
  exact ((Finset.range m).image (Quot.mk (link m a b))).card

/-- A count of exactly 23 determines the unordered pair of bases.
All real bases above one are quantified, including equal and transcendental bases. -/
theorem inverse (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    common 128 a b = 23 ↔
      (a^3 = a + 1 ∧ b^4 = b + 1) ∨ (b^3 = b + 1 ∧ a^4 = a + 1) := by
  sorry

/-- There is a single unordered solution, witnessed by the two specified roots. -/
theorem unique_pair :
    ∃ r q : ℝ, 1 < r ∧ 1 < q ∧ r^3 = r + 1 ∧ q^4 = q + 1 ∧ r ≠ q ∧
    ∀ a b : ℝ, 1 < a → 1 < b →
      (common 128 a b = 23 ↔ (a = r ∧ b = q) ∨ (b = r ∧ a = q)) := by
  sorry

/-- Every possible count at most 23, with attainment of each value. -/
theorem low_spectrum (k : ℕ) (hk : k ≤ 23) :
    (∃ a b : ℝ, 1 < a ∧ 1 < b ∧ common 128 a b = k) ↔
      k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 16 ∨ k = 19 ∨ k = 23 := by
  sorry

/-- Even all the counts up to length six together leave an alternative.
The rival fourth-degree equation is that of the square root of the golden ratio. -/
theorem sharpness :
    ∃ r q s : ℝ, 1 < r ∧ 1 < q ∧ 1 < s ∧ r^3 = r+1 ∧ q^4 = q+1 ∧ s^4 = s^2+1 ∧
      s ≠ q ∧ (∀ n : ℕ, n ≤ 6 → common (2^n) r q = common (2^n) r s) ∧
      common 64 r q = 23 ∧ common 128 r q = 23 ∧ common 128 r s = 19 := by
  sorry

open Polynomial

/-- The cubic discriminant and the quartic resultants of the numerator and
denominator of (2X-1)/X². Resultants here are over the rationals. -/
theorem arithmetic (r q : ℝ) (hr : 1 < r) (hq : 1 < q)
    (fr : r^3 = r+1) (fq : q^4 = q+1) :
    let f : ℚ[X] := X^3 - X - 1
    let g : ℚ[X] := X^4 - X - 1
    f.discr = -(common 128 r q : ℚ) ∧
    g.resultant (C 2 * X - 1) 4 1 = f.discr ∧
    g.resultant (X^2) 4 2 = 1 := by
  sorry

/-- The same shift-and-append step of the history, scaled by the base, gives
the derivative of the cubic and the normalized quartic expression. -/
theorem transition (r q : ℝ) (hr : 1 < r) (hq : 1 < q)
    (fr : r^3 = r+1) (fq : q^4 = q+1) :
    let u := r * (read r 37 - read r 18)
    let v := q * (read q 37 - read q 18)
    r*u = 3*r^2 - 1 ∧ u^2*(u-1) = (common 128 r q : ℝ) ∧
    v / q^4 = (2*q-1)/q^2 ∧ (2*q-1)/q^2 = 1-(1-1/q)^2 := by
  sorry

/-- Evaluation of a six-place word at a residue, with values reduced modulo 23. -/
def residue (z i : ℕ) : ℕ :=
  (i%2 + i/2%2*z + i/4%2*z^2 + i/8%2*z^3 + i/16%2*z^4 + i/32%2*z^5) % 23

/-- At 10 the cubic and its derivative vanish modulo 23. At 12 the quartic
and the screening numerator vanish. Just two unordered word pairs collide
under both reductions. The second is the six-bit complement of the first. -/
theorem residue_pairs :
    10^3 % 23 = (10 + 1 : ℕ) % 23 ∧ 3*10^2 % 23 = (1:ℕ) ∧
    12^4 % 23 = (12 + 1 : ℕ) % 23 ∧ 2*12 % 23 = (1:ℕ) ∧
    ∀ i j : ℕ, i < j → j < 64 →
      ((residue 10 i = residue 10 j ∧ residue 12 i = residue 12 j) ↔
        (i = 18 ∧ j = 37) ∨ (i = 26 ∧ j = 45)) := by
  sorry

/-- All four endpoints above are isolated vertices in the six-place graph. -/
theorem isolated (r q : ℝ) (hr : 1 < r) (hq : 1 < q)
    (fr : r^3 = r+1) (fq : q^4 = q+1) :
    ∀ i j : ℕ, i = 18 ∨ i = 37 ∨ i = 26 ∨ i = 45 → link 64 r q i j → i = j := by
  sorry

end Seven
