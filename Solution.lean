module
public import Bounds
public import Roots
public import Mathlib.Tactic.IntervalCases
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic.ComputeDegree
@[expose] public section
namespace Seven
set_option maxHeartbeats 1000000
/-- A count of exactly 23 determines the unordered pair of bases.
All real bases above one are quantified, including equal and transcendental bases. -/
theorem inverse (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    common 128 a b = 23 ↔
      (a^3 = a + 1 ∧ b^4 = b + 1) ∨ (b^3 = b + 1 ∧ a^4 = a + 1) := by
  constructor
  · intro h
    rcases (possibilities a b ha hb h.le).2 h with ⟨u,v⟩|⟨u,v⟩
    · left; unfold f1 at u; unfold f3 at v; constructor <;> linarith
    · right; unfold f1 at u; unfold f3 at v; constructor <;> linarith
  · rintro (⟨u,v⟩|⟨u,v⟩)
    · exact pair_128_1_3 (profile1 ha (by unfold f1; linarith)) (profile3 hb (by unfold f3; linarith))
    · exact (swap 128 a b).trans
        (pair_128_1_3 (profile1 hb (by unfold f1; linarith)) (profile3 ha (by unfold f3; linarith)))

/-- There is a single unordered solution, witnessed by the two specified roots. -/
theorem unique_pair :
    ∃ r q : ℝ, 1 < r ∧ 1 < q ∧ r^3 = r + 1 ∧ q^4 = q + 1 ∧ r ≠ q ∧
    ∀ a b : ℝ, 1 < a → 1 < b →
      (common 128 a b = 23 ↔ (a = r ∧ b = q) ∨ (b = r ∧ a = q)) := by
  obtain ⟨r,hr,fr⟩ := root1
  obtain ⟨q,hq,fq⟩ := root3
  have cr : r^3 = r+1 := by unfold f1 at fr; linarith
  have cq : q^4 = q+1 := by unfold f3 at fq; linarith
  have ne : r ≠ q := by
    rintro rfl
    have := pow_lt_pow_right₀ hr (by decide : 3 < 4)
    linarith
  have ur (x : ℝ) (hx : 1 < x) : x^3 = x+1 ↔ x = r := by
    refine ⟨fun h => ?_,fun e => e.symm ▸ cr⟩
    have he : f1 x = 0 := by unfold f1; linarith
    rcases lt_trichotomy x r with h'|h'|h'
    · exact False.elim ((rise1 hx h').ne (he.trans fr.symm))
    · exact h'
    · exact False.elim ((rise1 hr h').ne (fr.trans he.symm))
  have uq (x : ℝ) (hx : 1 < x) : x^4 = x+1 ↔ x = q := by
    refine ⟨fun h => ?_,fun e => e.symm ▸ cq⟩
    have he : f3 x = 0 := by unfold f3; linarith
    rcases lt_trichotomy x q with h'|h'|h'
    · exact False.elim ((rise3 hx h').ne (he.trans fq.symm))
    · exact h'
    · exact False.elim ((rise3 hq h').ne (fq.trans he.symm))
  refine ⟨r,q,hr,hq,cr,cq,ne,?_⟩
  intro a b ha hb
  rw [inverse a b ha hb,ur a ha,uq b hb,ur b hb,uq a ha]

/-- Every possible count at most 23, with attainment of each value. -/
theorem low_spectrum (k : ℕ) (hk : k ≤ 23) :
    (∃ a b : ℝ, 1 < a ∧ 1 < b ∧ common 128 a b = k) ↔
      k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 16 ∨ k = 19 ∨ k = 23 := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact (possibilities a b ha hb hk).1
  · obtain ⟨a,ha,h₀⟩ := root0
    obtain ⟨b,hb,h₁⟩ := root1
    obtain ⟨c,hc,h₂⟩ := root2
    obtain ⟨d,hd,h₃⟩ := root3
    obtain ⟨e,he,h₅⟩ := root5
    have p := profile0 ha h₀
    have q := profile1 hb h₁
    have r := profile2 hc h₂
    have s := profile3 hd h₃
    have t := profile5 he h₅
    rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨a,b,ha,hb,pair_128_0_1 p q⟩
    · exact ⟨a,c,ha,hc,pair_128_0_2 p r⟩
    · exact ⟨b,c,hb,hc,pair_128_1_2 q r⟩
    · exact ⟨a,e,ha,he,pair_128_0_5 p t⟩
    · exact ⟨a,d,ha,hd,pair_128_0_3 p s⟩
    · exact ⟨b,d,hb,hd,pair_128_1_3 q s⟩

/-- Even all the counts up to length six together leave an alternative.
The rival fourth-degree equation is that of the square root of the golden ratio. -/
theorem sharpness :
    ∃ r q s : ℝ, 1 < r ∧ 1 < q ∧ 1 < s ∧ r^3 = r+1 ∧ q^4 = q+1 ∧ s^4 = s^2+1 ∧
      s ≠ q ∧ (∀ n : ℕ, n ≤ 6 → common (2^n) r q = common (2^n) r s) ∧
      common 64 r q = 23 ∧ common 128 r q = 23 ∧ common 128 r s = 19 := by
  obtain ⟨r,hr,fr⟩ := root1
  obtain ⟨q,hq,fq⟩ := root3
  obtain ⟨s,hs,fs⟩ := root5
  have p := profile1 hr fr
  have t := profile3 hq fq
  have u := profile5 hs fs
  have c := pair_128_1_3 p t
  have d := pair_128_1_5 p u
  have ne : s ≠ q := by
    intro e
    rw [e] at d
    exact (by decide : (23:ℕ) ≠ 19) (c.symm.trans d)
  refine ⟨r,q,s,hr,hq,hs,?_,?_,?_,ne,?_,pair_64_1_3 p t,c,d⟩
  · unfold f1 at fr; linarith
  · unfold f3 at fq; linarith
  · unfold f5 at fs; linarith
  · intro n hn
    interval_cases n
    · exact (pair_1_1_3 p t).trans (pair_1_1_5 p u).symm
    · exact (pair_2_1_3 p t).trans (pair_2_1_5 p u).symm
    · exact (pair_4_1_3 p t).trans (pair_4_1_5 p u).symm
    · exact (pair_8_1_3 p t).trans (pair_8_1_5 p u).symm
    · exact (pair_16_1_3 p t).trans (pair_16_1_5 p u).symm
    · exact (pair_32_1_3 p t).trans (pair_32_1_5 p u).symm
    · exact (pair_64_1_3 p t).trans (pair_64_1_5 p u).symm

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
  intro f g
  have ck := (inverse r q hr hq).mpr (.inl ⟨fr,fq⟩)
  have hf : f.degree = 3 := by unfold f; compute_degree!
  have hg : g.natDegree ≤ 4 := by unfold g; compute_degree!
  have hd : f.discr = -23 := by
    rw [discr_of_degree_eq_three hf]
    norm_num [f,coeff_sub,coeff_X_pow,coeff_X,coeff_one]
  rw [ck,hd]
  refine ⟨by norm_num, ?_, ?_⟩
  · have ee : (C 2 * X - 1 : ℚ[X]) = C 2 * (X - C (1/2 : ℚ))^1 := by
      rw [pow_one,mul_sub,← map_mul]
      norm_num
    rw [ee,resultant_C_mul_right,resultant_X_sub_C_pow_right _ _ _ _ hg]
    norm_num [g]
  · rw [resultant_X_pow_right _ _ _ hg]
    norm_num [g,coeff_sub,coeff_X_pow,coeff_X,coeff_one]

/-- The same shift-and-append step of the history, scaled by the base, gives
the derivative of the cubic and the normalized quartic expression. -/
theorem transition (r q : ℝ) (hr : 1 < r) (hq : 1 < q)
    (fr : r^3 = r+1) (fq : q^4 = q+1) :
    let u := r * (read r 37 - read r 18)
    let v := q * (read q 37 - read q 18)
    r*u = 3*r^2 - 1 ∧ u^2*(u-1) = (common 128 r q : ℝ) ∧
    v / q^4 = (2*q-1)/q^2 ∧ (2*q-1)/q^2 = 1-(1-1/q)^2 := by
  intro u v
  have ck := (inverse r q hr hq).mpr (.inl ⟨fr,fq⟩)
  have eu : u = 1+3*r-r^2 := by
    norm_num [u,read]
    linarith only [fr,congrArg (· * r) fr,congrArg (· * r^2) fr,congrArg (· * r^3) fr]
  have ev : v = q^2*(2*q-1) := by
    norm_num [v,read]
    linarith only [fq,congrArg (· * q) fq,congrArg (· * q^2) fq]
  have hn : q ≠ 0 := by linarith
  rw [eu,ev,ck]
  refine ⟨?_,?_,?_,?_⟩
  · linarith
  · push_cast
    linarith only [fr,congrArg (· * r) fr,congrArg (· * r^2) fr,congrArg (· * r^3) fr]
  · field_simp
  · field_simp; ring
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
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  have cc : check (fun j => check (fun i => decide
      ((residue 10 i = residue 10 j ∧ residue 12 i = residue 12 j) ↔
        (i = 18 ∧ j = 37) ∨ (i = 26 ∧ j = 45))) j) 64 = true := by decide +kernel
  intro i j hij hj
  exact of_decide_eq_true (checked (checked cc j hj) i hij)

/-- All four endpoints above are isolated vertices in the six-place graph. -/
theorem isolated (r q : ℝ) (hr : 1 < r) (hq : 1 < q)
    (fr : r^3 = r+1) (fq : q^4 = q+1) :
    ∀ i j : ℕ, i = 18 ∨ i = 37 ∨ i = 26 ∨ i = 45 → link 64 r q i j → i = j := by
  have p := profile1 hr (by unfold f1; linarith)
  have t := profile3 hq (by unfold f3; linarith)
  have hh : ∀ i ∈ [18,37,26,45], check (fun j =>
      decide ((atB tab1 i = atB tab1 j ∨ atB tab3 i = atB tab3 j) → i = j)) 64 = true := by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
    decide +kernel
  rintro i j h ⟨hi,hj,he⟩
  have mem : i ∈ [18,37,26,45] := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
  have hv := of_decide_eq_true (checked (hh i mem) j hj)
  exact hv (he.imp (p i (by omega) j (by omega)).mp (t i (by omega) j (by omega)).mp)
end Seven
