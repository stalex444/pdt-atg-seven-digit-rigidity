module
public import Tables
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def f2 (x : ℝ) : ℝ := x^3 - x^2 - 1
def tab2 : ℕ := 45115808178112602240778014691336015219745022974640836419619609088386832304264887971293334143768348785683014400553944789949101231598279485767493484813992805109513549761303223598290384857822169851295346952609527840556756316358339635772764744175095932853371150826838747918596250827061799414744728409934867333376

def aux2Gt : List ℕ := [key 5 8,key 10 16,key 20 32,key 24 33,key 40 64,key 48 66,key 56 71]
theorem aux2Gt_sound (x : ℝ) (hx : 14654 < x * 10000)
    (hp : 0 < f2 x) :
    Valid x (0 < ·) aux2Gt := by
  have ht : 0 < x * 10000 - 14654 := sub_pos.mpr hx
  refine put 5 8 ?_ ?_
  · have idn : read x 8 - read x 5 = (f2 x) * (1) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 10 16 ?_ ?_
  · have idn : read x 16 - read x 10 = (f2 x) * (x) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x : ℝ) = ((x * 10000 - 14654) + 14654) / 10000 by ring]
    positivity
  refine put 20 32 ?_ ?_
  · have idn : read x 32 - read x 20 = (f2 x) * (x^2) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 : ℝ) = ((x * 10000 - 14654)^2 + 29308 * (x * 10000 - 14654) + 214739716) / 100000000 by ring]
    positivity
  refine put 24 33 ?_ ?_
  · have idn : read x 33 - read x 24 = (f2 x) * (x^2 - 1) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 - 1 : ℝ) = ((x * 10000 - 14654)^2 + 29308 * (x * 10000 - 14654) + 114739716) / 100000000 by ring]
    positivity
  refine put 40 64 ?_ ?_
  · have idn : read x 64 - read x 40 = (f2 x) * (x^3) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 : ℝ) = ((x * 10000 - 14654)^3 + 43962 * (x * 10000 - 14654)^2 + 644219148 * (x * 10000 - 14654) + 3146795798264) / 1000000000000 by ring]
    positivity
  refine put 48 66 ?_ ?_
  · have idn : read x 66 - read x 48 = (f2 x) * (x^3 - x) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 - x : ℝ) = ((x * 10000 - 14654)^3 + 43962 * (x * 10000 - 14654)^2 + 544219148 * (x * 10000 - 14654) + 1681395798264) / 1000000000000 by ring]
    positivity
  refine put 56 71 ?_ ?_
  · have idn : read x 71 - read x 56 = (f2 x) * (x^3 - x - 1) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 - x - 1 : ℝ) = ((x * 10000 - 14654)^3 + 43962 * (x * 10000 - 14654)^2 + 544219148 * (x * 10000 - 14654) + 681395798264) / 1000000000000 by ring]
    positivity
  exact empty_valid

theorem aux2Gt_result (x : ℝ) (hx : 14654 < x * 10000) (hu : x * 10000 < 14657)
    (hp : 0 < f2 x) :
    98 ≤ count 128 x := by
  have hz := interval (a := 14654) (b := 14657) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux2Gt_sound x hx hp
  have ok : chain 14654 14657 10000 10000 aux2Gt [0,1,2,4,3,5,8,6,9,7,10,16,12,11,17,18,13,14,20,32,19,15,21,24,33,22,34,25,36,23,26,35,28,37,40,64,27,38,29,41,65,30,39,42,48,66,44,68,31,43,49,67,50,45,69,72,46,52,70,51,73,47,53,56,71,74,80,54,76,57,75,81,55,58,82,77,60,78,84,96,59,83,61,79,85,88,97,62,86,98,89,100,63,87,90,99,92,101] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux2Lt : List ℕ := [key 8 5,key 16 10,key 32 20,key 33 24,key 64 40,key 66 48,key 71 56]
theorem aux2Lt_sound (x : ℝ) (hx : 14654 < x * 10000)
    (hp : f2 x < 0) :
    Valid x (0 < ·) aux2Lt := by
  have ht : 0 < x * 10000 - 14654 := sub_pos.mpr hx
  refine put 8 5 ?_ ?_
  · have idn : read x 5 - read x 8 = (-f2 x) * (1) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 16 10 ?_ ?_
  · have idn : read x 10 - read x 16 = (-f2 x) * (x) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x : ℝ) = ((x * 10000 - 14654) + 14654) / 10000 by ring]
    positivity
  refine put 32 20 ?_ ?_
  · have idn : read x 20 - read x 32 = (-f2 x) * (x^2) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 : ℝ) = ((x * 10000 - 14654)^2 + 29308 * (x * 10000 - 14654) + 214739716) / 100000000 by ring]
    positivity
  refine put 33 24 ?_ ?_
  · have idn : read x 24 - read x 33 = (-f2 x) * (x^2 - 1) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 - 1 : ℝ) = ((x * 10000 - 14654)^2 + 29308 * (x * 10000 - 14654) + 114739716) / 100000000 by ring]
    positivity
  refine put 64 40 ?_ ?_
  · have idn : read x 40 - read x 64 = (-f2 x) * (x^3) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 : ℝ) = ((x * 10000 - 14654)^3 + 43962 * (x * 10000 - 14654)^2 + 644219148 * (x * 10000 - 14654) + 3146795798264) / 1000000000000 by ring]
    positivity
  refine put 66 48 ?_ ?_
  · have idn : read x 48 - read x 66 = (-f2 x) * (x^3 - x) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 - x : ℝ) = ((x * 10000 - 14654)^3 + 43962 * (x * 10000 - 14654)^2 + 544219148 * (x * 10000 - 14654) + 1681395798264) / 1000000000000 by ring]
    positivity
  refine put 71 56 ?_ ?_
  · have idn : read x 56 - read x 71 = (-f2 x) * (x^3 - x - 1) := by
      norm_num [read, f2] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 - x - 1 : ℝ) = ((x * 10000 - 14654)^3 + 43962 * (x * 10000 - 14654)^2 + 544219148 * (x * 10000 - 14654) + 681395798264) / 1000000000000 by ring]
    positivity
  exact empty_valid

theorem aux2Lt_result (x : ℝ) (hx : 14654 < x * 10000) (hu : x * 10000 < 14657)
    (hp : f2 x < 0) :
    98 ≤ count 128 x := by
  have hz := interval (a := 14654) (b := 14657) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux2Lt_sound x hx hp
  have ok : chain 14654 14657 10000 10000 aux2Lt [0,1,2,4,3,8,5,6,9,16,10,7,12,17,11,18,13,32,20,14,19,33,24,21,15,34,22,25,36,35,26,23,64,40,37,28,27,38,65,41,29,66,48,42,39,30,68,44,67,49,43,31,50,72,69,45,70,52,46,51,73,80,74,71,56,53,47,54,76,81,75,57,82,58,55,77,96,84,78,60,83,59,97,88,85,79,61,98,86,62,89,100,99,90,87,63,104,101] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux2Eq : List ℕ := [key 122 119,key 120 111,key 117 111,key 113 95,key 107 95,key 103 94,key 99 63,key 87 63,key 90 63,key 79 61,key 80 47]
theorem aux2Eq_sound (x : ℝ) (hx : 14654 < x * 10000)
    (hp : f2 x = 0) :
    Valid x (· = 0) aux2Eq := by
  refine put 122 119 ?_ ?_
  · have idn : read x 119 - read x 122 = (f2 x) * (- 1) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 120 111 ?_ ?_
  · have idn : read x 111 - read x 120 = (f2 x) * (- x - 1) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 117 111 ?_ ?_
  · have idn : read x 111 - read x 117 = (f2 x) * (- x) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 113 95 ?_ ?_
  · have idn : read x 95 - read x 113 = (f2 x) * (- x^2 - x) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 107 95 ?_ ?_
  · have idn : read x 95 - read x 107 = (f2 x) * (- x^2) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 103 94 ?_ ?_
  · have idn : read x 94 - read x 103 = (f2 x) * (- x^2 + 1) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 99 63 ?_ ?_
  · have idn : read x 63 - read x 99 = (f2 x) * (- x^3 - x^2) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 87 63 ?_ ?_
  · have idn : read x 63 - read x 87 = (f2 x) * (- x^3) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 90 63 ?_ ?_
  · have idn : read x 63 - read x 90 = (f2 x) * (- x^3 - 1) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 79 61 ?_ ?_
  · have idn : read x 61 - read x 79 = (f2 x) * (- x^3 + x) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 80 47 ?_ ?_
  · have idn : read x 47 - read x 80 = (f2 x) * (- x^3 - x - 1) := by
      norm_num [read, f2] <;> ring
    rw [idn, hp]
    exact zero_mul _
  exact empty_valid

theorem aux2Eq_result (x : ℝ) (hx : 14654 < x * 10000) (hu : x * 10000 < 14657)
    (hp : f2 x = 0) :
    65 ≤ count 128 x ∧ Profile x tab2 := by
  have hz := interval (a := 14654) (b := 14657) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux2Eq_sound x hx hp
  have ok : chain 14654 14657 10000 10000 [] [0,1,2,4,3,8,6,9,16,12,17,18,13,32,19,33,34,25,36,35,64,27,38,65,66,68,67,50,72,70,51,73,80,54,76,81,82,77,84,59,85,62,89,100,63,101,91,102,105,94,108,95,114,109,110,115,111,118,121,119,124,123,125,126,127] = true := by decide +kernel
  have lower : 65 ≤ count 128 x := chain_sound hz empty_valid _ ok
  have hm : matchesReps tab2 1709416435414594899645636133910703169583554616644362533031557760025240429892372191636937182171617102304681606662579003779672989775037189894528410342807175424 65 aux2Eq = true := by decide +kernel
  exact ⟨lower,profile_sound lower hv hm⟩

end Seven
