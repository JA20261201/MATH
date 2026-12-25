import LongJoinExact
import LongJoinCentral
import LowCongruenceWitness
import RefinedListShadow
import FixedAlphabetCriterion
import VisibilityMean
import HighDistanceSpectrum
import Challenge
import OAThreeComplete
import OLS3Application
namespace OACutChallenge
universe u


theorem partial_two : PartialTwo.{u} := by
  classical
  intro α _ k T _ hk H m d Q hm hd he hq
  obtain ⟨attain, lower⟩ := OAGeneralRigidity.minimum_exact_partial hk H hm hd he hq
  refine ⟨attain, ?_⟩
  intro r hr
  obtain ⟨A, hA, cp⟩ := hr
  exact lower A hA r cp

theorem full_two : FullTwo.{u} := by
  classical
  intro α _ k T hk H m hm b q hb hbq
  let : Fintype (Code T) := Fintype.ofFinite _
  obtain ⟨attain, lower⟩ := OAGeneralRigidity.minimum_exact_power hk H hm hb hbq
  refine ⟨attain, ?_⟩
  intro r hr
  obtain ⟨A, hA, cp⟩ := hr
  exact lower A hA r cp

theorem partial_three : PartialThree.{u} := by
  classical
  intro α _ k T _ hk H m d Q hm hd he hq
  obtain ⟨attain, lower⟩ := OAThreeComplete.minimum_exact_partial hk H hm hd he hq
  refine ⟨attain, ?_⟩
  intro r hr
  obtain ⟨A, hA, cp⟩ := hr
  exact lower A hA r cp

theorem full_three : FullThree.{u} := by
  classical
  intro α _ k T hk H m hm b q hb hbq
  let : Fintype (Code T) := Fintype.ofFinite _
  obtain ⟨attain, lower⟩ := OAThreeComplete.minimum_exact_power hk H hm hb hbq
  refine ⟨attain, ?_⟩
  intro r hr
  obtain ⟨A, hA, cp⟩ := hr
  exact lower A hA r cp

end OACutChallenge
#check OLS3Application.minimum_nine
#print axioms OACutChallenge.partial_two
#print axioms OACutChallenge.full_two
#print axioms OACutChallenge.partial_three
#print axioms OACutChallenge.full_three
