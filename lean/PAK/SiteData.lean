import PAK.SiteC4_0
import PAK.SiteC4_12
import PAK.SiteC4_24
import PAK.SiteC4_32
import PAK.SiteC8_0
import PAK.SiteC8_12
import PAK.SiteC8_24
import PAK.SiteC8_32
import Mathlib.Tactic.FinCases
namespace PAK.Geometry.Site
theorem all_valid {h : ℕ} (hh : h = 4 ∨ h = 8) (k : Fin 38) : valid h k = true := by
  rcases hh with rfl|rfl
  · fin_cases k
    · exact good4_0
    · exact good4_1
    · exact good4_2
    · exact good4_3
    · exact good4_4
    · exact good4_5
    · exact good4_6
    · exact good4_7
    · exact good4_8
    · exact good4_9
    · exact good4_10
    · exact good4_11
    · exact good4_12
    · exact good4_13
    · exact good4_14
    · exact good4_15
    · exact good4_16
    · exact good4_17
    · exact good4_18
    · exact good4_19
    · exact good4_20
    · exact good4_21
    · exact good4_22
    · exact good4_23
    · exact good4_24
    · exact good4_25
    · exact good4_26
    · exact good4_27
    · exact good4_28
    · exact good4_29
    · exact good4_30
    · exact good4_31
    · exact good4_32
    · exact good4_33
    · exact good4_34
    · exact good4_35
    · exact good4_36
    · exact good4_37
  · fin_cases k
    · exact good8_0
    · exact good8_1
    · exact good8_2
    · exact good8_3
    · exact good8_4
    · exact good8_5
    · exact good8_6
    · exact good8_7
    · exact good8_8
    · exact good8_9
    · exact good8_10
    · exact good8_11
    · exact good8_12
    · exact good8_13
    · exact good8_14
    · exact good8_15
    · exact good8_16
    · exact good8_17
    · exact good8_18
    · exact good8_19
    · exact good8_20
    · exact good8_21
    · exact good8_22
    · exact good8_23
    · exact good8_24
    · exact good8_25
    · exact good8_26
    · exact good8_27
    · exact good8_28
    · exact good8_29
    · exact good8_30
    · exact good8_31
    · exact good8_32
    · exact good8_33
    · exact good8_34
    · exact good8_35
    · exact good8_36
    · exact good8_37
end PAK.Geometry.Site
