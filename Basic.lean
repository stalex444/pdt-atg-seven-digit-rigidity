module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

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

open Finset
noncomputable def count (m : ℕ) (x : ℝ) := ((range m).image (read x)).card

theorem via {m : ℕ} {a b : ℝ} {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : read a i = read a j ∨ read b i = read b j) :
    Quot.mk (link m a b) i = Quot.mk (link m a b) j :=
  Quot.sound (show link m a b i j from ⟨hi,hj,h⟩)

theorem common_ge {m : ℕ} {a b : ℝ} (c : ℕ → ℕ) (k : ℕ)
    (hc : ∀ i < k, ∃ j < m, c j = i)
    (h : ∀ i j, link m a b i j → c i = c j) : k ≤ common m a b := by
  classical
  let q := Quot.mk (link m a b)
  have sub : range k ⊆ ((range m).image q).image (Quot.lift c h) := by
    intro i hi
    obtain ⟨j,hj,he⟩ := hc i (mem_range.mp hi)
    exact mem_image.mpr ⟨q j, mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩,he⟩
  have hh := (card_le_card sub).trans card_image_le
  rw [card_range] at hh
  exact hh

theorem swap (m : ℕ) (a b : ℝ) : common m a b = common m b a := by
  have e : link m a b = link m b a := by
    funext i j
    simp only [link, or_comm]
  unfold common
  rw [e]

/-- Grow the visited set along an equality edge whenever possible.
Only the first vertex in each component can give two new readings. -/
theorem rank_bound (m : ℕ) (a b : ℝ) :
    count m a + count m b ≤ m + common m a b := by
  classical
  let q := Quot.mk (link m a b)
  let good := fun (s : Finset ℕ) =>
    (s.image (read a)).card + (s.image (read b)).card ≤ s.card + (s.image q).card
  suffices ∀ n : ℕ, ∀ s : Finset ℕ, s ⊆ range m → m ≤ s.card + n → good s →
      good (range m) by
    have hr := this m ∅ (by simp) (by simp) (by simp [good])
    simp only [good, card_range] at hr
    exact hr
  intro n
  induction n with
  | zero =>
    intro s hs hn hg
    have e := eq_of_subset_of_card_le hs (by simpa using hn)
    rwa [← e]
  | succ n ih =>
    intro s hs hn hg
    by_cases e : s = range m
    · rwa [← e]
    have next (i : ℕ) (hi : i < m) (hnm : i ∉ s)
        (hc : read a i ∈ s.image (read a) ∨ read b i ∈ s.image (read b) ∨ q i ∉ s.image q) :
        good (range m) := by
      have eq := card_insert_of_notMem hnm
      apply ih (insert i s) (insert_subset (mem_range.mpr hi) hs) (by omega)
      simp only [good, image_insert, eq] at hg ⊢
      have ha := card_insert_le (read a i) (s.image (read a))
      have hb := card_insert_le (read b i) (s.image (read b))
      have hq := card_le_card (subset_insert (q i) (s.image q))
      rcases hc with h|h|h
      · rw [insert_eq_of_mem h]; omega
      · rw [insert_eq_of_mem h]; omega
      · rw [card_insert_of_notMem h]; omega
    by_cases cross : ∃ i < m, i ∉ s ∧
        (read a i ∈ s.image (read a) ∨ read b i ∈ s.image (read b))
    · obtain ⟨i,hi,hni,he⟩ := cross
      exact next i hi hni (he.imp_right Or.inl)
    obtain ⟨i,hi,hni⟩ := not_subset.mp (show ¬ range m ⊆ s from fun h => e (Subset.antisymm hs h))
    apply next i (mem_range.mp hi) hni
    right; right
    have closed : ∀ i j, link m a b i j → j ∈ s → i ∈ s := by
      rintro u v ⟨hu,_,he⟩ hv
      by_contra hn'
      apply cross
      refine ⟨u,hu,hn',?_⟩
      exact he.imp (fun h => mem_image.mpr ⟨v,hv,h.symm⟩) (fun h => mem_image.mpr ⟨v,hv,h.symm⟩)
    let test := Quot.lift (fun z => z ∈ s) (show ∀ u v, link m a b u v → (u ∈ s) = (v ∈ s) by
      intro u v h
      exact propext ⟨closed v u ⟨h.2.1,h.1,h.2.2.imp Eq.symm Eq.symm⟩,closed u v h⟩)
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact hni (Eq.mp (congrArg test he) hj)

end Seven
