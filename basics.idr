import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Decidable
import Data.Void
import Syntax.PreorderReasoning

-- syntax
data Concept : Type where
  Atom : String -> Concept
  Top  : Concept
  Bot  : Concept
  Neg  : Concept -> Concept
  Or   : Concept -> Concept -> Concept
  And  : Concept -> Concept -> Concept
  Ex   : String -> Concept -> Concept
  All  : String -> Concept -> Concept

-- proof-relevant interpretation and semantics
record Interp where
  constructor MkI
  dom     : Type
  elems   : List dom
  tot     : (d : dom) -> Elem d elems
  atom    : String -> dom -> Type
  atomDec : (a : String) -> (d : dom) -> Dec $ atom a d
  role    : String -> dom -> dom -> Type
  roleDec : (r : String) -> (d : dom) -> (d' : dom) -> Dec $ role r d d'

Sat : (i : Interp) -> i.dom -> Concept -> Type
Sat i d (Atom a)  = i.atom a d
Sat i d Top       = Unit
Sat i d Bot       = Void
Sat i d (Neg x)   = Not $ Sat i d x
Sat i d (Or x y)  = Either (Sat i d x) (Sat i d y)
Sat i d (And x y) = (Sat i d x, Sat i d y)
Sat i d (Ex r c)  = Any (\e => (i.role r d e, Sat i e c)) i.elems
Sat i d (All r c) = All (\e => (i.role r d e -> Sat i e c)) i.elems

-- satisfyiability is decidable (recursively inherited upward from atomDec and roleDec)
satDec : (i : Interp) -> (e : i.dom) -> (c : Concept) -> Dec $ Sat i e c
satDec i e (Atom a)  = i.atomDec a e
satDec i e Top       = Yes ()
satDec i e Bot       = No id
satDec i e (Neg x)   = case satDec i e x of
                          -- contra is Not (Sat i e x) which is the construction of Sat i e (Neg x)
                          No contra => Yes contra 
                          -- prf is Sat i e x, we want to construct (Sat i e (Neg x)) -> Void,
                          -- but (Sat i e (Neg x)) is Not (Sat i e x), i.e., (Sat i e x) -> Void. So if we
                          -- if we are given a Sat i e x -> Void we can use our Sat i e x to get a Void
                          Yes prf   => No (\f => f prf)
satDec i e (And x y) = case satDec i e x of
                            -- contra is Sat i e x -> Void, so we can just construct our Sat i e (And x y) -> Void
                            -- which is by definition of Sat a (Sat i e x, Sat i e x) -> Void by taking the first
                            -- parameter and applying contra
                            No contra => No $ contra . fst
                            Yes prf   => case satDec i e y of
                                            No prf'  => No $ prf' . snd
                                            Yes prf' => Yes (prf, prf')
satDec i e (Or x y) = case satDec i e x of
                           No contra => case satDec i e y of
                                           No prf'  => No $ either contra prf'
                                           Yes prf' => Yes $ Right prf'
                           Yes prf   => Yes $ Left prf
satDec i d (Ex r c) = any decide i.elems
  where
    decide : (e : i.dom) -> Dec (i.role r d e, Sat i e c)
    decide e = case i.roleDec r d e of
                    (Yes prf)   => case satDec i e c of
                                        (Yes prf') => Yes (prf, prf')
                                        (No contra') => No $ contra' . snd
                    (No contra) => No $ contra . fst
satDec i d (All r c) = all decide i.elems
  where
    decide : (e : i.dom) -> Dec (i.role r d e -> Sat i e c)
    decide e = case i.roleDec r d e of
                    (Yes prf)   => case satDec i e c of
                                        (Yes prf')   => Yes (\_ => prf')
                                        (No contra') => No (\f => contra' (f prf))
                    (No contra) => Yes (\x => void $ contra x)

-- some first results
sumOfComplements : (i : Interp) -> (e : i.dom) -> (c : Concept) -> Sat i e (Or c (Neg c))
sumOfComplements i e c = case satDec i e c of
                              (Yes prf) => Left prf
                              (No contra) => Right contra

productOfComplements : (i : Interp) -> (e : i.dom) -> (c : Concept) -> (Not $ Sat i e (And c (Neg c)))
productOfComplements i e c prod = case satDec i e c of
                                       (Yes prf) => (snd prod) prf
                                       (No contra) => contra $ fst prod

doubleNegElim : (i : Interp) -> (e : i.dom) -> (c : Concept) -> Sat i e (Neg (Neg c)) -> Sat i e c
doubleNegElim i e c f = case satDec i e c of
                             (Yes prf) => prf
                             (No contra) => absurd $ f contra

doubleNegIntr : (i : Interp) -> (e : i.dom) -> (c : Concept) -> Sat i e c -> Sat i e (Neg (Neg c))
doubleNegIntr i e c f = ($ f)

deMorganAndLeft : (i : Interp) -> (e : i.dom) -> (c, d : Concept) -> Sat i e (Neg (And c d)) -> Sat i e (Or (Neg c) (Neg d))
deMorganAndLeft i e c d f = case satDec i e c of
                                 (Yes pc)    => Right (\pd => f (pc, pd))
                                 (No contra) => Left contra

deMorganAndRight : (i : Interp) -> (e : i.dom) -> (c, d : Concept) -> Sat i e (Or (Neg c) (Neg d)) -> Sat i e (Neg (And c d))
deMorganAndRight i e c d sum prod = either ($ fst prod) ($ snd prod) sum

deMorganOrLeft : (i : Interp) -> (e : i.dom) -> (c, d : Concept) -> Sat i e (Neg (Or c d)) -> Sat i e (And (Neg c) (Neg d))
deMorganOrLeft i e c d f = (f . Left, f . Right)

deMorganOrRight : (i : Interp) -> (e : i.dom) -> (c, d : Concept) -> Sat i e (And (Neg c) (Neg d)) -> Sat i e (Neg (Or c d))
deMorganOrRight i e c d prod sum = either (fst prod) (snd prod) sum

notExistsLeft : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> Sat i e (Neg (Ex r c)) -> Sat i e (All r (Neg c))
notExistsLeft i e r c f = mapProperty curry $ negAnyAll f

notExistsRight : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> Sat i e (All r (Neg c)) -> Sat i e (Neg (Ex r c))
notExistsRight i e r c f = allNegAny $ mapProperty uncurry f

notAll : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> (ds : List i.dom) ->
             Not (All (\d => i.role r e d -> Sat i d c) ds) -> Any (\d => (i.role r e d, Sat i d (Neg c))) ds
notAll i e r c [] f = absurd (f [])
notAll i e r c (d :: ds) f = case i.roleDec r e d of
  No notred => There (notAll i e r c ds (\rest => f $ absurd . notred :: rest))
  Yes red   => case satDec i d c of
    No  notcd => Here (red, notcd)
    Yes cd    => There (notAll i e r c ds (\rest => f ((const cd) :: rest)))

anyNot : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> (ds : List i.dom) ->
             Any (\d => (i.role r e d, Sat i d (Neg c))) ds -> Not (All (\d => i.role r e d -> Sat i d c) ds)
anyNot i e r c [] f g = absurd f
anyNot i e r c (d :: ds) f g = case i.roleDec r e d of
                                    (No contra) => ?anyNot_rhs_3
                                    (Yes prf)   => case satDec i d c of
                                                        (Yes x) => ?anyNot_rhs_4
                                                        (No contra) => ?anyNot_rhs_5


notAllLeft : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> Sat i e (Neg (All r c)) -> Sat i e (Ex r (Neg c))
notAllLeft i d r c = notAll i d r c i.elems

notAllRight : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> Sat i e (Ex r (Neg c)) -> Sat i e (Neg (All r c))
notAllRight i e r c x y = ?notAllRight_rhs

-- general concept inclusion
Sub : (i : Interp) -> Concept -> Concept -> Type
Sub i c d = (e : i.dom) -> Sat i e c -> Sat i e d

Equiv : (i : Interp) -> Concept -> Concept -> Type
Equiv i c d = (Sub i c d, Sub i d c)
