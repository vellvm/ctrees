(** * Functor, Applicative and Monad classes *)

(** Copied from coq-ext-lib 0.13.2, [theories/Structures/Functor.v],
    [theories/Structures/Applicative.v] and [theories/Structures/Monad.v].
    Only the three classes and the instances derived between them are kept;
    there is no monadic syntax here: trees are sequenced with [CTree.bind] and
    its syntax from [CTree.Core.CTreeDefinitions].

    The copied code is distributed under the following license:
<<
BSD 2-Clause License

Copyright (c) 2013, Gregory M. Malecha
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND
ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
>>
*)

Set Implicit Arguments.
Set Strict Implicit.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Functor *)

Class Functor@{d c} (F : Type@{d} -> Type@{c}) : Type :=
{ fmap : forall {A B : Type@{d}}, (A -> B) -> F A -> F B }.

Global Hint Mode Functor ! : typeclass_instances.

(** ** Applicative *)

Class Applicative@{d c} (T : Type@{d} -> Type@{c}) :=
{ pure : forall {A : Type@{d}}, A -> T A
; ap : forall {A B : Type@{d}}, T (A -> B) -> T A -> T B
}.

Global Hint Mode Applicative ! : typeclass_instances.

Section applicative.
  Set Maximal Implicit Insertion.

  Definition liftA@{d c} {T : Type@{d} -> Type@{c}} {AT : Applicative@{d c} T}
    {A B : Type@{d}} (f : A -> B) (aT : T A) : T B := ap (pure f) aT.

End applicative.

Section ApplicativeInstances.

  Universe d c.
  Context (T : Type@{d} -> Type@{c}) {AT : Applicative T}.

  Global Instance Functor_Applicative@{} : Functor T :=
  { fmap := @liftA _ _ }.

End ApplicativeInstances.

(** ** Monad *)

Class Monad@{d c} (m : Type@{d} -> Type@{c}) : Type :=
{ ret : forall {t : Type@{d}}, t -> m t
; bind : forall {t u : Type@{d}}, m t -> (t -> m u) -> m u
}.

Global Hint Mode Monad ! : typeclass_instances.

Section monadic.

  Definition liftM@{d c}
              {m : Type@{d} -> Type@{c}}
              {M : Monad m}
              {T U : Type@{d}} (f : T -> U) : m T -> m U :=
    fun x => bind x (fun x => ret (f x)).

  Definition apM@{d c}
              {m : Type@{d} -> Type@{c}}
              {M : Monad m}
              {A B : Type@{d}} (fM : m (A -> B)) (aM : m A) : m B :=
    bind fM (fun f => liftM f aM).

End monadic.

Section MonadInstances.

  Universe d c.
  Context (m : Type@{d} -> Type@{c}) {M : Monad m}.

  Global Instance Functor_Monad@{} : Functor m :=
  { fmap := @liftM _ _ }.

  Global Instance Applicative_Monad@{} : Applicative m :=
  { pure := @ret _ _
  ; ap := @apM _ _
  }.

End MonadInstances.
