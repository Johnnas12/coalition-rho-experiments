From Stdlib Require Import Lists.List Strings.String Strings.Ascii.
From Coalition Require Import Quorum Compiler.

Import ListNotations.
Open Scope string_scope.

Definition quoted (value : string) : string :=
  let mark := String (ascii_of_nat 34) EmptyString in
  mark ++ value ++ mark.

Definition channel_text (channel : Channel) : string :=
  match channel with
  | ChannelA => "a"
  | ChannelB => "b"
  | ChannelC => "c"
  end.

Definition validator_text (validator : Validator) : string :=
  match validator with
  | A => "A"
  | B => "B"
  | C => "C"
  | D => "D"
  end.

Definition block_text (block : Block) : string :=
  match block with X => "X" | Y => "Y" end.

Definition round_text (round : Round) : string :=
  match round with R0 => "0" | R1 => "1" end.

Fixpoint render_list (separator : string) (parts : list string) : string :=
  match parts with
  | [] => ""
  | [part] => part
  | part :: rest => part ++ separator ++ render_list separator rest
  end.

Definition render_send (message : Message) : string :=
  channel_text (message_channel message) ++ "!(" ++
  quoted (block_text (message_block message)) ++ ", " ++
  round_text (message_round message) ++ ")".

Definition render_receive (process : JoinProcess) (channel : Channel) : string :=
  "@" ++ quoted (block_text (join_block process)) ++ ", @" ++
  round_text (join_round process) ++ " <- " ++ channel_text channel.

Definition render_witness (process : JoinProcess) : string :=
  quoted "join_witness" ++ ", " ++
  quoted (block_text (join_block process)) ++ ", " ++
  round_text (join_round process) ++ ", " ++
  render_list ", "
    (map (fun channel => quoted (validator_text (channel_owner channel)))
      (join_channels process)).

Definition render_fixture (process : JoinProcess) (messages : list Message) : string :=
  "new " ++ render_list ", " (map channel_text (join_channels process)) ++
  ", stdout(`rho:io:stdout`) in { " ++
  render_list " | " (map render_send messages) ++
  " | for (" ++
  render_list " & " (map (render_receive process) (join_channels process)) ++
  ") { stdout!((" ++ render_witness process ++ ")) } }".
