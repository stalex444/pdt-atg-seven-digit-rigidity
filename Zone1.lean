module
public import Tables
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def f1 (x : ℝ) : ℝ := x^3 - x - 1
def tab1 : ℕ := 40885941894889721441955488754731660880386310862935925838515891234069903284776331053147359078675034829088531927545591167629599854310505500793062780769903442699849434551570346794874684869366238391277424246254230099685699579353023441992513554293029965212027409765550740572875264863492451414489666208925711728896

def aux1Gt : List ℕ := [key 3 8,key 6 16,key 12 17,key 17 32,key 13 33,key 24 34,key 34 64,key 40 65,key 26 66,key 48 68]
theorem aux1Gt_sound (x : ℝ) (hx : 13246 < x * 10000)
    (hp : 0 < f1 x) :
    Valid x (0 < ·) aux1Gt := by
  have ht : 0 < x * 10000 - 13246 := sub_pos.mpr hx
  refine put 3 8 ?_ ?_
  · have idn : read x 8 - read x 3 = (f1 x) * (1) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 6 16 ?_ ?_
  · have idn : read x 16 - read x 6 = (f1 x) * (x) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x : ℝ) = ((x * 10000 - 13246) + 13246) / 10000 by ring]
    positivity
  refine put 12 17 ?_ ?_
  · have idn : read x 17 - read x 12 = (f1 x) * (x - 1) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x - 1 : ℝ) = ((x * 10000 - 13246) + 3246) / 10000 by ring]
    positivity
  refine put 17 32 ?_ ?_
  · have idn : read x 32 - read x 17 = (f1 x) * (x^2 - x + 1) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 - x + 1 : ℝ) = ((x * 10000 - 13246)^2 + 16492 * (x * 10000 - 13246) + 142996516) / 100000000 by ring]
    positivity
  refine put 13 33 ?_ ?_
  · have idn : read x 33 - read x 13 = (f1 x) * (x^2) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 : ℝ) = ((x * 10000 - 13246)^2 + 26492 * (x * 10000 - 13246) + 175456516) / 100000000 by ring]
    positivity
  refine put 24 34 ?_ ?_
  · have idn : read x 34 - read x 24 = (f1 x) * (x^2 - x) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 - x : ℝ) = ((x * 10000 - 13246)^2 + 16492 * (x * 10000 - 13246) + 42996516) / 100000000 by ring]
    positivity
  refine put 34 64 ?_ ?_
  · have idn : read x 64 - read x 34 = (f1 x) * (x^3 - x^2 + x) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 - x^2 + x : ℝ) = ((x * 10000 - 13246)^3 + 29738 * (x * 10000 - 13246)^2 + 361449548 * (x * 10000 - 13246) + 1894131850936) / 1000000000000 by ring]
    positivity
  refine put 40 65 ?_ ?_
  · have idn : read x 65 - read x 40 = (f1 x) * (x^3 - x^2 + x - 1) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 - x^2 + x - 1 : ℝ) = ((x * 10000 - 13246)^3 + 29738 * (x * 10000 - 13246)^2 + 361449548 * (x * 10000 - 13246) + 894131850936) / 1000000000000 by ring]
    positivity
  refine put 26 66 ?_ ?_
  · have idn : read x 66 - read x 26 = (f1 x) * (x^3) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 : ℝ) = ((x * 10000 - 13246)^3 + 39738 * (x * 10000 - 13246)^2 + 526369548 * (x * 10000 - 13246) + 2324097010936) / 1000000000000 by ring]
    positivity
  refine put 48 68 ?_ ?_
  · have idn : read x 68 - read x 48 = (f1 x) * (x^3 - x^2) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 - x^2 : ℝ) = ((x * 10000 - 13246)^3 + 29738 * (x * 10000 - 13246)^2 + 261449548 * (x * 10000 - 13246) + 569531850936) / 1000000000000 by ring]
    positivity
  exact empty_valid

theorem aux1Gt_result (x : ℝ) (hx : 13246 < x * 10000) (hu : x * 10000 < 13249)
    (hp : 0 < f1 x) :
    98 ≤ count 128 x := by
  have hz := interval (a := 13246) (b := 13249) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux1Gt_sound x hx hp
  have ok : chain 13246 13249 10000 10000 aux1Gt [0,1,2,4,3,8,5,6,16,9,10,7,12,17,32,18,11,20,13,33,14,19,24,34,64,21,36,22,15,25,35,40,65,26,66,37,23,28,38,48,68,41,27,42,67,72,29,39,44,49,69,30,50,70,80,43,73,52,74,45,31,46,51,56,76,81,96,82,53,75,54,84,47,57,77,97,58,78,83,88,98,55,60,85,100,86,59,79,89,99,104,90,61,101,62,87,92,102] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux1Lt : List ℕ := [key 8 3,key 16 6,key 32 17,key 17 12,key 33 13,key 64 34,key 34 24,key 65 40,key 66 26,key 68 48]
theorem aux1Lt_sound (x : ℝ) (hx : 13246 < x * 10000)
    (hp : f1 x < 0) :
    Valid x (0 < ·) aux1Lt := by
  have ht : 0 < x * 10000 - 13246 := sub_pos.mpr hx
  refine put 8 3 ?_ ?_
  · have idn : read x 3 - read x 8 = (-f1 x) * (1) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 16 6 ?_ ?_
  · have idn : read x 6 - read x 16 = (-f1 x) * (x) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x : ℝ) = ((x * 10000 - 13246) + 13246) / 10000 by ring]
    positivity
  refine put 32 17 ?_ ?_
  · have idn : read x 17 - read x 32 = (-f1 x) * (x^2 - x + 1) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 - x + 1 : ℝ) = ((x * 10000 - 13246)^2 + 16492 * (x * 10000 - 13246) + 142996516) / 100000000 by ring]
    positivity
  refine put 17 12 ?_ ?_
  · have idn : read x 12 - read x 17 = (-f1 x) * (x - 1) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x - 1 : ℝ) = ((x * 10000 - 13246) + 3246) / 10000 by ring]
    positivity
  refine put 33 13 ?_ ?_
  · have idn : read x 13 - read x 33 = (-f1 x) * (x^2) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 : ℝ) = ((x * 10000 - 13246)^2 + 26492 * (x * 10000 - 13246) + 175456516) / 100000000 by ring]
    positivity
  refine put 64 34 ?_ ?_
  · have idn : read x 34 - read x 64 = (-f1 x) * (x^3 - x^2 + x) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 - x^2 + x : ℝ) = ((x * 10000 - 13246)^3 + 29738 * (x * 10000 - 13246)^2 + 361449548 * (x * 10000 - 13246) + 1894131850936) / 1000000000000 by ring]
    positivity
  refine put 34 24 ?_ ?_
  · have idn : read x 24 - read x 34 = (-f1 x) * (x^2 - x) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 - x : ℝ) = ((x * 10000 - 13246)^2 + 16492 * (x * 10000 - 13246) + 42996516) / 100000000 by ring]
    positivity
  refine put 65 40 ?_ ?_
  · have idn : read x 40 - read x 65 = (-f1 x) * (x^3 - x^2 + x - 1) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 - x^2 + x - 1 : ℝ) = ((x * 10000 - 13246)^3 + 29738 * (x * 10000 - 13246)^2 + 361449548 * (x * 10000 - 13246) + 894131850936) / 1000000000000 by ring]
    positivity
  refine put 66 26 ?_ ?_
  · have idn : read x 26 - read x 66 = (-f1 x) * (x^3) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 : ℝ) = ((x * 10000 - 13246)^3 + 39738 * (x * 10000 - 13246)^2 + 526369548 * (x * 10000 - 13246) + 2324097010936) / 1000000000000 by ring]
    positivity
  refine put 68 48 ?_ ?_
  · have idn : read x 48 - read x 68 = (-f1 x) * (x^3 - x^2) := by
      norm_num [read, f1] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 - x^2 : ℝ) = ((x * 10000 - 13246)^3 + 29738 * (x * 10000 - 13246)^2 + 261449548 * (x * 10000 - 13246) + 569531850936) / 1000000000000 by ring]
    positivity
  exact empty_valid

theorem aux1Lt_result (x : ℝ) (hx : 13246 < x * 10000) (hu : x * 10000 < 13249)
    (hp : f1 x < 0) :
    98 ≤ count 128 x := by
  have hz := interval (a := 13246) (b := 13249) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux1Lt_sound x hx hp
  have ok : chain 13246 13249 10000 10000 aux1Lt [0,1,2,4,8,3,5,16,6,9,10,32,17,12,7,18,11,20,33,13,64,34,24,19,14,36,21,22,65,40,35,25,15,66,26,37,68,48,38,28,23,41,72,67,42,27,69,49,44,39,29,80,70,50,30,73,43,52,74,45,96,81,76,71,51,46,31,82,53,75,84,54,97,77,57,47,98,88,83,78,58,100,85,60,55,86,104,99,89,79,59,90,101,61,112,102,92,87] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux1Eq : List ℕ := [key 124 119,key 121 111,key 19 14,key 120 95,key 115 95,key 110 95,key 39 29,key 113 63,key 103 63,key 108 63,key 93 63,key 79 59,key 87 62,key 96 31]
theorem aux1Eq_sound (x : ℝ) (hx : 13246 < x * 10000)
    (hp : f1 x = 0) :
    Valid x (· = 0) aux1Eq := by
  refine put 124 119 ?_ ?_
  · have idn : read x 119 - read x 124 = (f1 x) * (- 1) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 121 111 ?_ ?_
  · have idn : read x 111 - read x 121 = (f1 x) * (- x) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 19 14 ?_ ?_
  · have idn : read x 14 - read x 19 = (f1 x) * (- x + 1) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 120 95 ?_ ?_
  · have idn : read x 95 - read x 120 = (f1 x) * (- x^2 - 1) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 115 95 ?_ ?_
  · have idn : read x 95 - read x 115 = (f1 x) * (- x^2) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 110 95 ?_ ?_
  · have idn : read x 95 - read x 110 = (f1 x) * (- x^2 + x - 1) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 39 29 ?_ ?_
  · have idn : read x 29 - read x 39 = (f1 x) * (- x^2 + x) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 113 63 ?_ ?_
  · have idn : read x 63 - read x 113 = (f1 x) * (- x^3 - x) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 103 63 ?_ ?_
  · have idn : read x 63 - read x 103 = (f1 x) * (- x^3) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 108 63 ?_ ?_
  · have idn : read x 63 - read x 108 = (f1 x) * (- x^3 - 1) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 93 63 ?_ ?_
  · have idn : read x 63 - read x 93 = (f1 x) * (- x^3 + x^2 - x) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 79 59 ?_ ?_
  · have idn : read x 59 - read x 79 = (f1 x) * (- x^3 + x^2) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 87 62 ?_ ?_
  · have idn : read x 62 - read x 87 = (f1 x) * (- x^3 + x^2 - x + 1) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 96 31 ?_ ?_
  · have idn : read x 31 - read x 96 = (f1 x) * (- x^3 - x^2 - 1) := by
      norm_num [read, f1] <;> ring
    rw [idn, hp]
    exact zero_mul _
  exact empty_valid

theorem aux1Eq_result (x : ℝ) (hx : 13246 < x * 10000) (hu : x * 10000 < 13249)
    (hp : f1 x = 0) :
    59 ≤ count 128 x ∧ Profile x tab1 := by
  have hz := interval (a := 13246) (b := 13249) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux1Eq_sound x hx hp
  have ok : chain 13246 13249 10000 10000 [] [0,1,2,4,3,5,6,9,10,7,18,11,20,13,14,21,22,15,26,37,23,41,27,29,30,43,52,74,45,31,82,53,75,54,47,58,55,86,59,90,61,87,105,91,63,94,107,116,109,95,117,118,111,122,119,123,125,126,127] = true := by decide +kernel
  have lower : 59 ≤ count 128 x := chain_sound hz empty_valid _ ok
  have hm : matchesReps tab1 6073067150013433084632274502719226052453986111497915815275535771333401251976736193712598971770528833380897925755802445622722309430775315038464 59 aux1Eq = true := by decide +kernel
  exact ⟨lower,profile_sound lower hv hm⟩

end Seven
