From Stdlib Require Import Lists.List Strings.String.
From Coalition Require Import Quorum Compiler Renderer.

Import ListNotations.
Open Scope string_scope.
Set Printing Depth 1000.

Eval vm_compute in
  render_fixture (compile_join abc_derivation X R0)
    [message_a_x; message_b_x; message_c_x].
Eval vm_compute in
  render_fixture (compile_join abc_derivation X R0)
    [message_a_x; message_b_x; message_c_y].
