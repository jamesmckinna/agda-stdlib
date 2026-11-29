------------------------------------------------------------------------
-- The Agda standard library
--
-- The type for booleans and some operations
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

module Data.Bool.Base where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥)
open import Level using (Level; zero)
open import Relation.Binary.Core using (Rel)

private
  variable
    a : Level
    A : Set a

------------------------------------------------------------------------
-- The boolean type

open import Agda.Builtin.Bool public

------------------------------------------------------------------------
-- Relations

infix 4 _<_ _≤_

data _<_ : Rel Bool zero where
  f<t : false < true

{-
-- Attempting to replace the definitions below with use of `ReflClosure`
-- causes a cyclic module dependency, which could only be broken by moving
-- these definitions to `Data.Bool.Relation.Binary.Base` or some such

open import Relation.Binary.Construct.Closure.Reflexive
  using (ReflClosure; [_]; refl)
_≤_ : Rel Bool zero
_≤_ = ReflClosure _<_

pattern f≤t = [ f<t ]
pattern b≤b = refl
-}

data _≤_ (b c : Bool) : Set where
  ≤-strict : b < c → b ≤ c
  ≤-reflexive : b ≡ c → b ≤ c

pattern f≤t = ≤-strict f<t
pattern b≤b = ≤-reflexive refl

------------------------------------------------------------------------
-- Boolean operations

infixr 6 _∧_
infixr 5 _∨_ _xor_

not : Bool → Bool
not true  = false
not false = true

_∧_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ b = false

_∨_ : Bool → Bool → Bool
true  ∨ b = true
false ∨ b = b

_xor_ : Bool → Bool → Bool
true  xor b = not b
false xor b = b

------------------------------------------------------------------------
-- Conversion to Set

-- A function mapping true to an inhabited type and false to an empty
-- type.
T : Bool → Set
T true  = ⊤
T false = ⊥

------------------------------------------------------------------------
-- Other operations

infix 0 if_then_else_

if_then_else_ : Bool → A → A → A
if true  then t else f = t
if false then t else f = f
