module
public import Tables
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def f4 (x : ℝ) : ℝ := x^4 - x^3 - 1
def tab4 : ℕ := 57100429077195344495564443975661519304656878865015922639766350976091903271532559502465970982603199544645914856318480362165949920049546582669897590604747392443617281584518947388685826171778782822930039518628055691764991605333222458838348249296043258332465594354270200658154659891359371751141119764459992252672

def aux4Gt : List ℕ := [key 9 16,key 18 32,key 36 64,key 52 73]
theorem aux4Gt_sound (x : ℝ) (hx : 13801 < x * 10000)
    (hp : 0 < f4 x) :
    Valid x (0 < ·) aux4Gt := by
  have ht : 0 < x * 10000 - 13801 := sub_pos.mpr hx
  refine put 9 16 ?_ ?_
  · have idn : read x 16 - read x 9 = (f4 x) * (1) := by
      norm_num [read, f4] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 18 32 ?_ ?_
  · have idn : read x 32 - read x 18 = (f4 x) * (x) := by
      norm_num [read, f4] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x : ℝ) = ((x * 10000 - 13801) + 13801) / 10000 by ring]
    positivity
  refine put 36 64 ?_ ?_
  · have idn : read x 64 - read x 36 = (f4 x) * (x^2) := by
      norm_num [read, f4] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 : ℝ) = ((x * 10000 - 13801)^2 + 27602 * (x * 10000 - 13801) + 190467601) / 100000000 by ring]
    positivity
  refine put 52 73 ?_ ?_
  · have idn : read x 73 - read x 52 = (f4 x) * (x^2 - 1) := by
      norm_num [read, f4] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 - 1 : ℝ) = ((x * 10000 - 13801)^2 + 27602 * (x * 10000 - 13801) + 90467601) / 100000000 by ring]
    positivity
  exact empty_valid

theorem aux4Gt_result (x : ℝ) (hx : 13801 < x * 10000) (hu : x * 10000 < 13804)
    (hp : 0 < f4 x) :
    98 ≤ count 128 x := by
  have hz := interval (a := 13801) (b := 13804) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux4Gt_sound x hx hp
  have ok : chain 13801 13804 10000 10000 aux4Gt [0,1,2,4,3,8,5,6,9,16,10,7,12,17,11,18,32,13,20,14,19,33,24,34,21,15,22,36,64,25,35,26,40,23,37,65,28,38,66,27,41,48,68,42,29,39,67,30,44,72,49,69,43,50,70,31,45,52,73,80,46,74,51,71,56,76,53,81,47,54,75,82,96,57,77,84,58,78,55,83,97,60,88,98,85,59,79,86,100,61,89,99,62,90,104,87,101,92] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux4Lt : List ℕ := [key 16 9,key 32 18,key 64 36,key 73 52]
theorem aux4Lt_sound (x : ℝ) (hx : 13801 < x * 10000)
    (hp : f4 x < 0) :
    Valid x (0 < ·) aux4Lt := by
  have ht : 0 < x * 10000 - 13801 := sub_pos.mpr hx
  refine put 16 9 ?_ ?_
  · have idn : read x 9 - read x 16 = (-f4 x) * (1) := by
      norm_num [read, f4] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 32 18 ?_ ?_
  · have idn : read x 18 - read x 32 = (-f4 x) * (x) := by
      norm_num [read, f4] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x : ℝ) = ((x * 10000 - 13801) + 13801) / 10000 by ring]
    positivity
  refine put 64 36 ?_ ?_
  · have idn : read x 36 - read x 64 = (-f4 x) * (x^2) := by
      norm_num [read, f4] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 : ℝ) = ((x * 10000 - 13801)^2 + 27602 * (x * 10000 - 13801) + 190467601) / 100000000 by ring]
    positivity
  refine put 73 52 ?_ ?_
  · have idn : read x 52 - read x 73 = (-f4 x) * (x^2 - 1) := by
      norm_num [read, f4] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 - 1 : ℝ) = ((x * 10000 - 13801)^2 + 27602 * (x * 10000 - 13801) + 90467601) / 100000000 by ring]
    positivity
  exact empty_valid

theorem aux4Lt_result (x : ℝ) (hx : 13801 < x * 10000) (hu : x * 10000 < 13804)
    (hp : f4 x < 0) :
    98 ≤ count 128 x := by
  have hz := interval (a := 13801) (b := 13804) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux4Lt_sound x hx hp
  have ok : chain 13801 13804 10000 10000 aux4Lt [0,1,2,4,3,8,5,6,16,9,10,7,12,17,32,18,11,20,13,14,33,19,24,34,21,64,36,22,15,25,35,40,26,65,37,23,28,66,38,48,41,27,68,42,29,67,39,72,44,30,49,69,50,43,70,80,73,52,45,31,74,46,51,71,56,76,81,53,96,82,75,54,47,57,84,77,58,78,97,83,55,88,60,98,85,59,100,86,79,89,61,99,104,90,62,101,87,92] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux4Eq : List ℕ := [key 118 111,key 116 95,key 109 95,key 112 63,key 105 63,key 91 63,key 82 47]
theorem aux4Eq_sound (x : ℝ) (hx : 13801 < x * 10000)
    (hp : f4 x = 0) :
    Valid x (· = 0) aux4Eq := by
  refine put 118 111 ?_ ?_
  · have idn : read x 111 - read x 118 = (f4 x) * (- 1) := by
      norm_num [read, f4] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 116 95 ?_ ?_
  · have idn : read x 95 - read x 116 = (f4 x) * (- x - 1) := by
      norm_num [read, f4] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 109 95 ?_ ?_
  · have idn : read x 95 - read x 109 = (f4 x) * (- x) := by
      norm_num [read, f4] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 112 63 ?_ ?_
  · have idn : read x 63 - read x 112 = (f4 x) * (- x^2 - x - 1) := by
      norm_num [read, f4] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 105 63 ?_ ?_
  · have idn : read x 63 - read x 105 = (f4 x) * (- x^2 - x) := by
      norm_num [read, f4] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 91 63 ?_ ?_
  · have idn : read x 63 - read x 91 = (f4 x) * (- x^2) := by
      norm_num [read, f4] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 82 47 ?_ ?_
  · have idn : read x 47 - read x 82 = (f4 x) * (- x^2 - 1) := by
      norm_num [read, f4] <;> ring
    rw [idn, hp]
    exact zero_mul _
  exact empty_valid

theorem aux4Eq_result (x : ℝ) (hx : 13801 < x * 10000) (hu : x * 10000 < 13804)
    (hp : f4 x = 0) :
    82 ≤ count 128 x ∧ Profile x tab4 := by
  have hz := interval (a := 13801) (b := 13804) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux4Eq_sound x hx hp
  have ok : chain 13801 13804 10000 10000 [] [0,1,2,4,3,8,5,6,16,10,7,12,17,32,20,14,33,24,34,21,64,25,35,40,65,28,66,41,68,42,29,67,72,49,69,43,70,52,74,51,71,56,76,53,96,57,84,58,78,97,88,98,85,59,100,89,99,104,101,92,102,105,106,93,103,94,113,107,116,110,115,120,117,111,121,122,119,124,123,125,126,127] = true := by decide +kernel
  have lower : 82 ≤ count 128 x := chain_sound hz empty_valid _ ok
  have hm : matchesReps tab4 148911173298287634148861504805463146236490534389532348176408589435498876971852179240088281206014779952852322888385384460864006422483926241374198060055092475355678519435608983284762077506171612299520 82 aux4Eq = true := by decide +kernel
  exact ⟨lower,profile_sound lower hv hm⟩

end Seven
