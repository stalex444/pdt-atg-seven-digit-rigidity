module
public import Chains
@[expose] public section
namespace Seven
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- A table of byte-sized natural numbers, low byte first. -/
def atB (t i : ℕ) : ℕ := (t >>> (8*i)) % 256

def check (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && check p n

theorem checked {p : ℕ → Bool} {m : ℕ} (h : check p m = true) :
    ∀ i < m, p i = true := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact h.1
    · exact ih h.2 i hl

/-- Equality partition of all seven-place readings. -/
def Profile (x : ℝ) (t : ℕ) : Prop :=
  ∀ i < 128, ∀ j < 128, read x i = read x j ↔ atB t i = atB t j

def matchesReps (t reps n : ℕ) (ks : List ℕ) : Bool :=
  check (fun i => decide (atB t i < n) &&
    (i == atB reps (atB t i) || ks.contains (key i (atB reps (atB t i))))) 128

theorem profile_sound {t reps n : ℕ} {ks : List ℕ} {x : ℝ}
    (hc : n ≤ count 128 x) (hv : Valid x (· = 0) ks)
    (hm : matchesReps t reps n ks = true) : Profile x t := by
  have ht := checked hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.contains_iff_mem] at ht
  let f := fun u => read x (atB reps u)
  have he (i) (hi : i < 128) : read x i = f (atB t i) := by
    rcases (ht i hi).2 with h|h
    · exact congrArg (read x) h
    · exact (sub_eq_zero.mp (hv _ _ h)).symm
  have hs : (range 128).image (read x) ⊆ (range n).image f := by
    intro v h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨atB t i,mem_range.mpr (ht i (mem_range.mp hi)).1,(he i (mem_range.mp hi)).symm⟩
  have hin : Set.InjOn f ↑(range n) := by
    apply injOn_of_card_image_eq
    exact le_antisymm card_image_le ((card_range n).le.trans (hc.trans (card_le_card hs)))
  intro i hi j hj
  rw [he i hi, he j hj]
  exact ⟨fun h => hin (mem_range.mpr (ht i hi).1) (mem_range.mpr (ht j hj).1) h,congrArg f⟩

/-- The two proposed maps agree and their joint range contains all k labels. -/
def splitCheck (m k t u l r w : ℕ) : Bool :=
  check (fun i => atB l (atB t i) == atB r (atB u i)) m &&
  check (fun j => decide (atB w j < m) && (atB l (atB t (atB w j)) == j)) k

theorem split_sound {m k t u l r w : ℕ} {a b : ℝ}
    (ha : Profile a t) (hb : Profile b u) (hm : m ≤ 128)
    (hc : splitCheck m k t u l r w = true) : k ≤ common m a b := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
  have eq := checked h₁
  have cov := checked h₂
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at eq cov
  apply common_ge (fun i => atB l (atB t i))
  · exact fun i hi => ⟨atB w i,cov i hi⟩
  · rintro i j ⟨hi,hj,hij⟩
    rcases hij with h|h
    · exact congrArg (atB l) ((ha i (by omega) j (by omega)).mp h)
    · rw [eq i hi,eq j hj,(hb i (by omega) j (by omega)).mp h]

/-- Each non-root points to an equal-reading vertex with smaller rank. -/
def forestCheck (m k t u parent depth : ℕ) : Bool :=
  check (fun i => let j := atB parent i
                  (decide (atB depth i < k) && j == i) ||
                  (decide (j < m) && decide (atB depth j < atB depth i) &&
                    (atB t i == atB t j || atB u i == atB u j))) m

def rootsOk (m k parent depth roots : ℕ) : Bool :=
  check (fun i => !(atB parent i == i) || (decide (atB depth i < k) &&
      (atB roots (atB depth i) == i))) m

theorem forest_sound {m k t u parent depth roots : ℕ} {a b : ℝ}
    (ha : Profile a t) (hb : Profile b u) (hm : m ≤ 128)
    (hc : forestCheck m k t u parent depth = true)
    (hr : rootsOk m k parent depth roots = true) : common m a b ≤ k := by
  classical
  have edges := checked hc
  have ends := checked hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq] at edges ends
  let q := Quot.mk (link m a b)
  let cover := (range k).image (fun z => q (atB roots z))
  have reachable : ∀ n i : ℕ, i < m → atB depth i < n → q i ∈ cover := by
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi hd
      rcases edges i hi with ⟨hk,he⟩|⟨⟨hp,hdp⟩,he⟩
      · have h := ends i hi
        rw [he] at h
        simp at h
        exact mem_image.mpr ⟨atB depth i,mem_range.mpr hk,congrArg q h.2⟩
      · have hq : q i = q (atB parent i) :=
          via hi hp (he.imp ((ha i (by omega) _ (by omega)).mpr) ((hb i (by omega) _ (by omega)).mpr))
        rw [hq]
        exact ih _ hp (by omega)
  have sub : (range m).image q ⊆ cover := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact reachable (atB depth i+1) i (mem_range.mp hi) (Nat.lt_succ_self _)
  exact (card_le_card sub).trans (card_image_le.trans (card_range k).le)
end Seven
