module
public import Tables
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def f5 (x : ℝ) : ℝ := x^4 - x^2 - 1
def tab5 : ℕ := 58510384477084804752514681148924678468989546579577045155550159470621047535571663626307357975728620789214054429680630334226511045026784885168300890537738945705131900272487568656986652184213622590803418001936990588748648779875583723651671196425533564649563302395266208232357104235851159292480516951889875697920

def aux5Gt : List ℕ := [key 5 16,key 10 32,key 20 64,key 26 37,key 52 74]
theorem aux5Gt_sound (x : ℝ) (hx : 12719 < x * 10000)
    (hp : 0 < f5 x) :
    Valid x (0 < ·) aux5Gt := by
  have ht : 0 < x * 10000 - 12719 := sub_pos.mpr hx
  refine put 5 16 ?_ ?_
  · have idn : read x 16 - read x 5 = (f5 x) * (1) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 10 32 ?_ ?_
  · have idn : read x 32 - read x 10 = (f5 x) * (x) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x : ℝ) = ((x * 10000 - 12719) + 12719) / 10000 by ring]
    positivity
  refine put 20 64 ?_ ?_
  · have idn : read x 64 - read x 20 = (f5 x) * (x^2) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 : ℝ) = ((x * 10000 - 12719)^2 + 25438 * (x * 10000 - 12719) + 161772961) / 100000000 by ring]
    positivity
  refine put 26 37 ?_ ?_
  · have idn : read x 37 - read x 26 = (f5 x) * (x - 1) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x - 1 : ℝ) = ((x * 10000 - 12719) + 2719) / 10000 by ring]
    positivity
  refine put 52 74 ?_ ?_
  · have idn : read x 74 - read x 52 = (f5 x) * (x^2 - x) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 - x : ℝ) = ((x * 10000 - 12719)^2 + 15438 * (x * 10000 - 12719) + 34582961) / 100000000 by ring]
    positivity
  exact empty_valid

theorem aux5Gt_result (x : ℝ) (hx : 12719 < x * 10000) (hu : x * 10000 < 12722)
    (hp : 0 < f5 x) :
    98 ≤ count 128 x := by
  have hz := interval (a := 12719) (b := 12722) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux5Gt_sound x hx hp
  have ok : chain 12719 12722 10000 10000 aux5Gt [0,1,2,4,8,3,5,16,6,9,10,32,17,12,7,18,20,64,11,33,34,13,24,19,14,36,21,65,40,22,66,35,25,68,15,26,37,48,38,28,72,41,23,67,42,69,80,27,49,44,70,39,50,29,73,30,52,74,96,43,81,76,45,56,71,82,51,46,84,31,53,75,97,54,98,77,88,57,83,78,100,47,58,85,60,104,86,55,99,89,79,90,101,112,59,102,92,61] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux5Lt : List ℕ := [key 16 5,key 32 10,key 64 20,key 37 26,key 74 52]
theorem aux5Lt_sound (x : ℝ) (hx : 12719 < x * 10000)
    (hp : f5 x < 0) :
    Valid x (0 < ·) aux5Lt := by
  have ht : 0 < x * 10000 - 12719 := sub_pos.mpr hx
  refine put 16 5 ?_ ?_
  · have idn : read x 5 - read x 16 = (-f5 x) * (1) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 32 10 ?_ ?_
  · have idn : read x 10 - read x 32 = (-f5 x) * (x) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x : ℝ) = ((x * 10000 - 12719) + 12719) / 10000 by ring]
    positivity
  refine put 64 20 ?_ ?_
  · have idn : read x 20 - read x 64 = (-f5 x) * (x^2) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 : ℝ) = ((x * 10000 - 12719)^2 + 25438 * (x * 10000 - 12719) + 161772961) / 100000000 by ring]
    positivity
  refine put 37 26 ?_ ?_
  · have idn : read x 26 - read x 37 = (-f5 x) * (x - 1) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x - 1 : ℝ) = ((x * 10000 - 12719) + 2719) / 10000 by ring]
    positivity
  refine put 74 52 ?_ ?_
  · have idn : read x 52 - read x 74 = (-f5 x) * (x^2 - x) := by
      norm_num [read, f5] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 - x : ℝ) = ((x * 10000 - 12719)^2 + 15438 * (x * 10000 - 12719) + 34582961) / 100000000 by ring]
    positivity
  exact empty_valid

theorem aux5Lt_result (x : ℝ) (hx : 12719 < x * 10000) (hu : x * 10000 < 12722)
    (hp : f5 x < 0) :
    98 ≤ count 128 x := by
  have hz := interval (a := 12719) (b := 12722) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux5Lt_sound x hx hp
  have ok : chain 12719 12722 10000 10000 aux5Lt [0,1,2,4,8,3,16,5,6,9,32,10,17,12,18,7,64,20,33,11,34,24,13,19,36,14,65,21,40,66,22,35,25,68,48,37,26,15,38,72,28,41,67,23,42,80,69,49,27,44,70,50,39,73,29,96,74,52,30,43,81,76,56,45,82,71,51,46,84,97,75,53,31,98,54,88,77,57,83,100,78,58,47,85,104,60,86,99,55,89,112,101,90,79,59,102,92,105] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux5Eq : List ℕ := [key 122 111,key 117 95,key 112 79,key 107 63,key 97 31]
theorem aux5Eq_sound (x : ℝ) (hx : 12719 < x * 10000)
    (hp : f5 x = 0) :
    Valid x (· = 0) aux5Eq := by
  refine put 122 111 ?_ ?_
  · have idn : read x 111 - read x 122 = (f5 x) * (- 1) := by
      norm_num [read, f5] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 117 95 ?_ ?_
  · have idn : read x 95 - read x 117 = (f5 x) * (- x) := by
      norm_num [read, f5] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 112 79 ?_ ?_
  · have idn : read x 79 - read x 112 = (f5 x) * (- x - 1) := by
      norm_num [read, f5] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 107 63 ?_ ?_
  · have idn : read x 63 - read x 107 = (f5 x) * (- x^2) := by
      norm_num [read, f5] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 97 31 ?_ ?_
  · have idn : read x 31 - read x 97 = (f5 x) * (- x^2 - x) := by
      norm_num [read, f5] <;> ring
    rw [idn, hp]
    exact zero_mul _
  exact empty_valid

theorem aux5Eq_result (x : ℝ) (hx : 12719 < x * 10000) (hu : x * 10000 < 12722)
    (hp : f5 x = 0) :
    84 ≤ count 128 x ∧ Profile x tab5 := by
  have hz := interval (a := 12719) (b := 12722) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux5Eq_sound x hx hp
  have ok : chain 12719 12722 10000 10000 [] [0,1,2,4,8,3,16,6,9,32,17,12,18,64,33,34,24,19,36,65,40,66,35,25,68,48,38,72,41,67,42,80,49,44,70,50,73,96,43,81,76,56,82,51,46,84,97,98,88,57,83,100,58,85,104,86,99,89,112,59,102,92,105,87,106,113,108,114,93,116,107,120,115,110,117,118,121,122,124,119,123,125,126,127] = true := by decide +kernel
  have lower : 84 ≤ count 128 x := chain_sound hz empty_valid _ ok
  have hm : matchesReps tab5 9759042653276508228234240849875265850354901770756604985925690404183768146656478410652908096740427882743679453063590353561113720975181918271730132264470921291792131951553874059614803905004413430356115712 84 aux5Eq = true := by decide +kernel
  exact ⟨lower,profile_sound lower hv hm⟩

end Seven
