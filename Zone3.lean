module
public import Tables
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def f3 (x : ℝ) : ℝ := x^4 - x - 1
def tab3 : ℕ := 57100428868080430011665129268553216207615891164189301005327742209663174465107617785485017951783568111534856461340746679154470943500125133270983171786825845223863575229044258593772916438958323688444469627880098562262004006641875477384047716923291446971136575824438383783062244796317507111343582017903409627392

def aux3Gt : List ℕ := [key 3 16,key 6 32,key 12 64,key 20 33,key 40 66]
theorem aux3Gt_sound (x : ℝ) (hx : 12206 < x * 10000)
    (hp : 0 < f3 x) :
    Valid x (0 < ·) aux3Gt := by
  have ht : 0 < x * 10000 - 12206 := sub_pos.mpr hx
  refine put 3 16 ?_ ?_
  · have idn : read x 16 - read x 3 = (f3 x) * (1) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 6 32 ?_ ?_
  · have idn : read x 32 - read x 6 = (f3 x) * (x) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x : ℝ) = ((x * 10000 - 12206) + 12206) / 10000 by ring]
    positivity
  refine put 12 64 ?_ ?_
  · have idn : read x 64 - read x 12 = (f3 x) * (x^2) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 : ℝ) = ((x * 10000 - 12206)^2 + 24412 * (x * 10000 - 12206) + 148986436) / 100000000 by ring]
    positivity
  refine put 20 33 ?_ ?_
  · have idn : read x 33 - read x 20 = (f3 x) * (x - 1) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x - 1 : ℝ) = ((x * 10000 - 12206) + 2206) / 10000 by ring]
    positivity
  refine put 40 66 ?_ ?_
  · have idn : read x 66 - read x 40 = (f3 x) * (x^2 - x) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 - x : ℝ) = ((x * 10000 - 12206)^2 + 14412 * (x * 10000 - 12206) + 26926436) / 100000000 by ring]
    positivity
  exact empty_valid

theorem aux3Gt_result (x : ℝ) (hx : 12206 < x * 10000) (hu : x * 10000 < 12209)
    (hp : 0 < f3 x) :
    98 ≤ count 128 x := by
  have hz := interval (a := 12206) (b := 12209) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux3Gt_sound x hx hp
  have ok : chain 12206 12209 10000 10000 aux3Gt [0,1,2,4,8,3,16,5,6,32,9,10,17,12,64,18,7,20,33,34,11,24,36,13,65,19,14,40,66,21,68,22,35,48,25,72,37,26,38,15,28,41,67,80,42,69,23,49,44,70,96,73,50,27,74,39,52,29,81,76,30,43,56,82,45,71,84,97,51,46,98,75,88,53,100,77,54,31,57,83,78,104,58,85,47,60,86,99,112,89,101,90,55,102,79,92,105,59] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux3Lt : List ℕ := [key 16 3,key 32 6,key 64 12,key 33 20,key 66 40]
theorem aux3Lt_sound (x : ℝ) (hx : 12206 < x * 10000)
    (hp : f3 x < 0) :
    Valid x (0 < ·) aux3Lt := by
  have ht : 0 < x * 10000 - 12206 := sub_pos.mpr hx
  refine put 16 3 ?_ ?_
  · have idn : read x 3 - read x 16 = (-f3 x) * (1) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 32 6 ?_ ?_
  · have idn : read x 6 - read x 32 = (-f3 x) * (x) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x : ℝ) = ((x * 10000 - 12206) + 12206) / 10000 by ring]
    positivity
  refine put 64 12 ?_ ?_
  · have idn : read x 12 - read x 64 = (-f3 x) * (x^2) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 : ℝ) = ((x * 10000 - 12206)^2 + 24412 * (x * 10000 - 12206) + 148986436) / 100000000 by ring]
    positivity
  refine put 33 20 ?_ ?_
  · have idn : read x 20 - read x 33 = (-f3 x) * (x - 1) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x - 1 : ℝ) = ((x * 10000 - 12206) + 2206) / 10000 by ring]
    positivity
  refine put 66 40 ?_ ?_
  · have idn : read x 40 - read x 66 = (-f3 x) * (x^2 - x) := by
      norm_num [read, f3] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 - x : ℝ) = ((x * 10000 - 12206)^2 + 14412 * (x * 10000 - 12206) + 26926436) / 100000000 by ring]
    positivity
  exact empty_valid

theorem aux3Lt_result (x : ℝ) (hx : 12206 < x * 10000) (hu : x * 10000 < 12209)
    (hp : f3 x < 0) :
    98 ≤ count 128 x := by
  have hz := interval (a := 12206) (b := 12209) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux3Lt_sound x hx hp
  have ok : chain 12206 12209 10000 10000 aux3Lt [0,1,2,4,8,16,3,5,32,6,9,10,17,64,12,18,33,20,7,34,24,11,36,65,13,19,66,40,14,21,68,48,35,22,25,72,37,26,38,80,67,41,28,15,42,69,49,23,96,70,44,73,50,27,74,52,39,81,29,76,82,56,43,30,97,84,71,45,51,98,46,88,75,53,100,77,54,83,57,31,104,78,58,85,112,99,86,60,47,89,101,90,55,102,105,92,79,59] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux3Eq : List ℕ := [key 124 111,key 121 95,key 107 94,key 115 63,key 87 61,key 112 47,key 86 47]
theorem aux3Eq_sound (x : ℝ) (hx : 12206 < x * 10000)
    (hp : f3 x = 0) :
    Valid x (· = 0) aux3Eq := by
  refine put 124 111 ?_ ?_
  · have idn : read x 111 - read x 124 = (f3 x) * (- 1) := by
      norm_num [read, f3] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 121 95 ?_ ?_
  · have idn : read x 95 - read x 121 = (f3 x) * (- x) := by
      norm_num [read, f3] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 107 94 ?_ ?_
  · have idn : read x 94 - read x 107 = (f3 x) * (- x + 1) := by
      norm_num [read, f3] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 115 63 ?_ ?_
  · have idn : read x 63 - read x 115 = (f3 x) * (- x^2) := by
      norm_num [read, f3] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 87 61 ?_ ?_
  · have idn : read x 61 - read x 87 = (f3 x) * (- x^2 + x) := by
      norm_num [read, f3] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 112 47 ?_ ?_
  · have idn : read x 47 - read x 112 = (f3 x) * (- x^2 - 1) := by
      norm_num [read, f3] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 86 47 ?_ ?_
  · have idn : read x 47 - read x 86 = (f3 x) * (- x^2 + x - 1) := by
      norm_num [read, f3] <;> ring
    rw [idn, hp]
    exact zero_mul _
  exact empty_valid

theorem aux3Eq_result (x : ℝ) (hx : 12206 < x * 10000) (hu : x * 10000 < 12209)
    (hp : f3 x = 0) :
    82 ≤ count 128 x ∧ Profile x tab3 := by
  have hz := interval (a := 12206) (b := 12209) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux3Eq_sound x hx hp
  have ok : chain 12206 12209 10000 10000 [] [0,1,2,4,8,16,5,32,9,10,17,64,18,33,34,24,36,65,19,66,21,68,48,25,72,37,26,38,80,42,69,49,96,73,50,27,74,52,81,76,82,97,51,98,88,53,100,77,54,83,104,58,85,112,89,101,90,55,102,105,59,106,113,108,114,91,116,93,120,109,115,110,117,118,121,122,124,119,123,125,126,127] = true := by decide +kernel
  have lower : 82 ≤ count 128 x := chain_sound hz empty_valid _ ok
  have hm : matchesReps tab3 148911173228395173176421010282319781463552663255928306237081800480009514652489984086945030626270881919957354345639519837904886014367273399025303425691127166350252217419880461404921799391692481233152 82 aux3Eq = true := by decide +kernel
  exact ⟨lower,profile_sound lower hv hm⟩

end Seven
