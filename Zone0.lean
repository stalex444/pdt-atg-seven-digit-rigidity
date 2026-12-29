module
public import Tables
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def f0 (x : ℝ) : ℝ := x^2 - x - 1
def tab0 : ℕ := 37361053478871310234175280347880666269159777581546503531102698686336876152813634079287289017704569926505398070374697500382300688513862730285154134322961818467186520567938344637239950384903039473738770172298960297323610640993330463399987224938075816401823670229703151847602034663254976483363811552203399889152

def aux0Gt : List ℕ := [key 3 4,key 6 8,key 12 16,key 24 32,key 28 35,key 48 64,key 52 67,key 56 70]
theorem aux0Gt_sound (x : ℝ) (hx : 16179 < x * 10000)
    (hp : 0 < f0 x) :
    Valid x (0 < ·) aux0Gt := by
  have ht : 0 < x * 10000 - 16179 := sub_pos.mpr hx
  refine put 3 4 ?_ ?_
  · have idn : read x 4 - read x 3 = (f0 x) * (1) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 6 8 ?_ ?_
  · have idn : read x 8 - read x 6 = (f0 x) * (x) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x : ℝ) = ((x * 10000 - 16179) + 16179) / 10000 by ring]
    positivity
  refine put 12 16 ?_ ?_
  · have idn : read x 16 - read x 12 = (f0 x) * (x^2) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 : ℝ) = ((x * 10000 - 16179)^2 + 32358 * (x * 10000 - 16179) + 261760041) / 100000000 by ring]
    positivity
  refine put 24 32 ?_ ?_
  · have idn : read x 32 - read x 24 = (f0 x) * (x^3) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 : ℝ) = ((x * 10000 - 16179)^3 + 48537 * (x * 10000 - 16179)^2 + 785280123 * (x * 10000 - 16179) + 4235015703339) / 1000000000000 by ring]
    positivity
  refine put 28 35 ?_ ?_
  · have idn : read x 35 - read x 28 = (f0 x) * (x^3 - 1) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 - 1 : ℝ) = ((x * 10000 - 16179)^3 + 48537 * (x * 10000 - 16179)^2 + 785280123 * (x * 10000 - 16179) + 3235015703339) / 1000000000000 by ring]
    positivity
  refine put 48 64 ?_ ?_
  · have idn : read x 64 - read x 48 = (f0 x) * (x^4) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^4 : ℝ) = ((x * 10000 - 16179)^4 + 64716 * (x * 10000 - 16179)^3 + 1570560246 * (x * 10000 - 16179)^2 + 16940062813356 * (x * 10000 - 16179) + 68518319064321681) / 10000000000000000 by ring]
    positivity
  refine put 52 67 ?_ ?_
  · have idn : read x 67 - read x 52 = (f0 x) * (x^4 - 1) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^4 - 1 : ℝ) = ((x * 10000 - 16179)^4 + 64716 * (x * 10000 - 16179)^3 + 1570560246 * (x * 10000 - 16179)^2 + 16940062813356 * (x * 10000 - 16179) + 58518319064321681) / 10000000000000000 by ring]
    positivity
  refine put 56 70 ?_ ?_
  · have idn : read x 70 - read x 56 = (f0 x) * (x^4 - x) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^4 - x : ℝ) = ((x * 10000 - 16179)^4 + 64716 * (x * 10000 - 16179)^3 + 1570560246 * (x * 10000 - 16179)^2 + 15940062813356 * (x * 10000 - 16179) + 52339319064321681) / 10000000000000000 by ring]
    positivity
  exact empty_valid

theorem aux0Gt_result (x : ℝ) (hx : 16179 < x * 10000) (hu : x * 10000 < 16182)
    (hp : 0 < f0 x) :
    98 ≤ count 128 x := by
  have hz := interval (a := 16179) (b := 16182) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux0Gt_sound x hx hp
  have ok : chain 16179 16182 10000 10000 aux0Gt [0,1,2,3,4,5,6,8,7,9,10,11,12,16,13,17,14,18,15,19,20,21,22,24,32,23,25,33,26,34,27,28,35,36,29,37,30,38,40,31,39,41,42,43,44,48,64,45,49,65,46,50,66,47,51,52,67,68,53,69,54,56,70,72,55,57,71,73,58,74,59,60,75,76,80,61,77,81,62,78,82,63,79,83,84,85,86,88,96,87,89,97,90,98,91,92,99,100] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux0Lt : List ℕ := [key 4 3,key 8 6,key 16 12,key 32 24,key 35 28,key 64 48,key 67 52,key 70 56]
theorem aux0Lt_sound (x : ℝ) (hx : 16179 < x * 10000)
    (hp : f0 x < 0) :
    Valid x (0 < ·) aux0Lt := by
  have ht : 0 < x * 10000 - 16179 := sub_pos.mpr hx
  refine put 4 3 ?_ ?_
  · have idn : read x 3 - read x 4 = (-f0 x) * (1) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 8 6 ?_ ?_
  · have idn : read x 6 - read x 8 = (-f0 x) * (x) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x : ℝ) = ((x * 10000 - 16179) + 16179) / 10000 by ring]
    positivity
  refine put 16 12 ?_ ?_
  · have idn : read x 12 - read x 16 = (-f0 x) * (x^2) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 : ℝ) = ((x * 10000 - 16179)^2 + 32358 * (x * 10000 - 16179) + 261760041) / 100000000 by ring]
    positivity
  refine put 32 24 ?_ ?_
  · have idn : read x 24 - read x 32 = (-f0 x) * (x^3) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 : ℝ) = ((x * 10000 - 16179)^3 + 48537 * (x * 10000 - 16179)^2 + 785280123 * (x * 10000 - 16179) + 4235015703339) / 1000000000000 by ring]
    positivity
  refine put 35 28 ?_ ?_
  · have idn : read x 28 - read x 35 = (-f0 x) * (x^3 - 1) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 - 1 : ℝ) = ((x * 10000 - 16179)^3 + 48537 * (x * 10000 - 16179)^2 + 785280123 * (x * 10000 - 16179) + 3235015703339) / 1000000000000 by ring]
    positivity
  refine put 64 48 ?_ ?_
  · have idn : read x 48 - read x 64 = (-f0 x) * (x^4) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^4 : ℝ) = ((x * 10000 - 16179)^4 + 64716 * (x * 10000 - 16179)^3 + 1570560246 * (x * 10000 - 16179)^2 + 16940062813356 * (x * 10000 - 16179) + 68518319064321681) / 10000000000000000 by ring]
    positivity
  refine put 67 52 ?_ ?_
  · have idn : read x 52 - read x 67 = (-f0 x) * (x^4 - 1) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^4 - 1 : ℝ) = ((x * 10000 - 16179)^4 + 64716 * (x * 10000 - 16179)^3 + 1570560246 * (x * 10000 - 16179)^2 + 16940062813356 * (x * 10000 - 16179) + 58518319064321681) / 10000000000000000 by ring]
    positivity
  refine put 70 56 ?_ ?_
  · have idn : read x 56 - read x 70 = (-f0 x) * (x^4 - x) := by
      norm_num [read, f0] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^4 - x : ℝ) = ((x * 10000 - 16179)^4 + 64716 * (x * 10000 - 16179)^3 + 1570560246 * (x * 10000 - 16179)^2 + 15940062813356 * (x * 10000 - 16179) + 52339319064321681) / 10000000000000000 by ring]
    positivity
  exact empty_valid

theorem aux0Lt_result (x : ℝ) (hx : 16179 < x * 10000) (hu : x * 10000 < 16182)
    (hp : f0 x < 0) :
    98 ≤ count 128 x := by
  have hz := interval (a := 16179) (b := 16182) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux0Lt_sound x hx hp
  have ok : chain 16179 16182 10000 10000 aux0Lt [0,1,2,4,3,5,8,6,9,7,10,16,12,11,17,13,18,14,20,19,15,21,32,24,22,33,25,23,34,26,36,35,28,27,37,29,40,38,30,41,39,31,42,64,48,44,43,65,49,45,66,50,46,68,67,52,51,47,69,53,72,70,56,54,73,71,57,55,74,58,80,76,75,60,59,81,77,61,82,78,62,84,83,79,63,85,96,88,86,97,89,87,98,90,100,99,92,91] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux0Eq : List ℕ := [key 124 123,key 121 119,key 116 111,key 115 111,key 105 95,key 103 95,key 100 91,key 84 63,key 83 63,key 79 63,key 73 55,key 76 59]
theorem aux0Eq_sound (x : ℝ) (hx : 16179 < x * 10000)
    (hp : f0 x = 0) :
    Valid x (· = 0) aux0Eq := by
  refine put 124 123 ?_ ?_
  · have idn : read x 123 - read x 124 = (f0 x) * (- 1) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 121 119 ?_ ?_
  · have idn : read x 119 - read x 121 = (f0 x) * (- x) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 116 111 ?_ ?_
  · have idn : read x 111 - read x 116 = (f0 x) * (- x^2 - 1) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 115 111 ?_ ?_
  · have idn : read x 111 - read x 115 = (f0 x) * (- x^2) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 105 95 ?_ ?_
  · have idn : read x 95 - read x 105 = (f0 x) * (- x^3 - x) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 103 95 ?_ ?_
  · have idn : read x 95 - read x 103 = (f0 x) * (- x^3) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 100 91 ?_ ?_
  · have idn : read x 91 - read x 100 = (f0 x) * (- x^3 - 1) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 84 63 ?_ ?_
  · have idn : read x 63 - read x 84 = (f0 x) * (- x^4 - x^2 - 1) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 83 63 ?_ ?_
  · have idn : read x 63 - read x 83 = (f0 x) * (- x^4 - x^2) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 79 63 ?_ ?_
  · have idn : read x 63 - read x 79 = (f0 x) * (- x^4) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 73 55 ?_ ?_
  · have idn : read x 55 - read x 73 = (f0 x) * (- x^4 - x) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 76 59 ?_ ?_
  · have idn : read x 59 - read x 76 = (f0 x) * (- x^4 - 1) := by
      norm_num [read, f0] <;> ring
    rw [idn, hp]
    exact zero_mul _
  exact empty_valid

theorem aux0Eq_result (x : ℝ) (hx : 16179 < x * 10000) (hu : x * 10000 < 16182)
    (hp : f0 x = 0) :
    54 ≤ count 128 x ∧ Profile x tab0 := by
  have hz := interval (a := 16179) (b := 16182) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux0Eq_sound x hx hp
  have ok : chain 16179 16182 10000 10000 [] [0,1,2,4,5,8,9,10,16,17,18,20,21,32,33,34,36,37,40,41,42,64,65,66,68,69,72,73,74,80,81,82,84,85,96,97,98,100,101,104,105,106,112,113,114,116,117,120,121,122,124,125,126,127] = true := by decide +kernel
  have lower : 54 ≤ count 128 x := chain_sound hz empty_valid _ ok
  have hm : matchesReps tab0 5523422396448434560278977338762894268704287503468412840057285815862238236122356221059531915447172096729029982024719965494309945600 54 aux0Eq = true := by decide +kernel
  exact ⟨lower,profile_sound lower hv hm⟩

end Seven
