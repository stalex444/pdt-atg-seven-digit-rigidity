module
public import Bern

@[expose] public section
namespace Seven
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Balanced quaternary encoding of a signed difference of digit polynomials. -/
def key (i j : ℕ) : ℕ :=
  (1 + (j % 2) - (i % 2)) + 4*((1 + (j / 2 % 2) - (i / 2 % 2)) + 4*((1 + (j / 4 % 2) - (i / 4 % 2)) + 4*((1 + (j / 8 % 2) - (i / 8 % 2)) + 4*((1 + (j / 16 % 2) - (i / 16 % 2)) + 4*((1 + (j / 32 % 2) - (i / 32 % 2)) + 4*((1 + (j / 64 % 2) - (i / 64 % 2))))))))

theorem peel {i j u v r s : ℕ} (h : 1+j%2-i%2 + 4*r = 1+v%2-u%2 + 4*s) :
    (j%2:ℕ) + u%2 = v%2 + i%2 ∧ r = s := by omega

theorem key_sound {i j u v : ℕ} (x : ℝ) (h : key i j = key u v) :
    read x j - read x i = read x v - read x u := by
  unfold key at h
  obtain ⟨d0,h⟩ := peel h
  obtain ⟨d1,h⟩ := peel h
  obtain ⟨d2,h⟩ := peel h
  obtain ⟨d3,h⟩ := peel h
  obtain ⟨d4,h⟩ := peel h
  obtain ⟨d5,h⟩ := peel h
  have d6 := (peel (i := i/ 64) (j := j / 64) (u := u / 64) (v := v / 64) (r := 0) (s := 0) (by simpa using h)).1
  have e0 := congrArg (Nat.cast : ℕ → ℝ) d0
  have e1 := congrArg (Nat.cast : ℕ → ℝ) d1
  have e2 := congrArg (Nat.cast : ℕ → ℝ) d2
  have e3 := congrArg (Nat.cast : ℕ → ℝ) d3
  have e4 := congrArg (Nat.cast : ℕ → ℝ) d4
  have e5 := congrArg (Nat.cast : ℕ → ℝ) d5
  have e6 := congrArg (Nat.cast : ℕ → ℝ) d6
  push_cast at e0 e1 e2 e3 e4 e5 e6
  unfold read
  linarith only [e0, congrArg (· * x) e1, congrArg (· * x^2) e2, congrArg (· * x^3) e3,
    congrArg (· * x^4) e4, congrArg (· * x^5) e5, congrArg (· * x^6) e6]

def Valid (x : ℝ) (R : ℝ → Prop) (ks : List ℕ) : Prop :=
  ∀ i j : ℕ, key i j ∈ ks → R (read x j - read x i)

theorem put {x : ℝ} {R : ℝ → Prop} {ks : List ℕ} (i j : ℕ)
    (h : R (read x j - read x i)) (ht : Valid x R ks) :
    Valid x R (key i j :: ks) := by
  intro u v he
  rcases List.mem_cons.mp he with he|he
  · rwa [key_sound x he]
  · exact ht u v he

theorem empty_valid {x : ℝ} {R : ℝ → Prop} : Valid x R [] := by
  intro i j h
  simp at h

/-- Successive gaps are positive by coefficients or by an additional list of proved keys. -/
def chain (a b c d : ℕ) (ks : List ℕ) : List ℕ → Bool
  | [] => true
  | [i] => decide (i < 128)
  | i :: j :: t => decide (i < 128) && (less a b c d i j || (ks.contains (key i j))) &&
      chain a b c d ks (j :: t)

theorem chain_sound {x : ℝ} {a b c d : ℕ} {ks : List ℕ}
    (hz : Zone a b c d x) (he : Valid x (0 < ·) ks) (ws : List ℕ)
    (h : chain a b c d ks ws = true) : ws.length ≤ count 128 x := by
  have both : ∀ t, chain a b c d ks t = true →
      (∀ i ∈ t, i < 128) ∧ (t.map (read x)).IsChain (· < ·) := by
    intro t
    induction t with
    | nil => simp
    | cons i t ih =>
      cases t with
      | nil => simp [chain]
      | cons j t =>
        intro hh
        simp only [chain, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
          List.contains_iff_mem] at hh
        obtain ⟨⟨hi,hij⟩,ht⟩ := hh
        obtain ⟨hb,hc⟩ := ih ht
        refine ⟨?_,List.IsChain.cons_cons ?_ hc⟩
        · simpa only [List.forall_mem_cons] using And.intro hi hb
        · rcases hij with hl|hl
          · obtain ⟨y,hy,hpos,rfl⟩ := hz
            exact less_sound a b c d i j y hy hpos hl
          · exact sub_pos.mp (he i j hl)
  obtain ⟨hb,hc⟩ := both ws h
  have hn : (ws.map (read x)).Nodup := hc.pairwise.imp (fun h' => ne_of_lt h')
  have hs : (ws.map (read x)).toFinset ⊆ (range 128).image (read x) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact mem_image.mpr ⟨i,mem_range.mpr (hb i hi),rfl⟩
  have hc' := card_le_card hs
  rw [List.toFinset_card_of_nodup hn, List.length_map] at hc'
  exact hc'

end Seven
