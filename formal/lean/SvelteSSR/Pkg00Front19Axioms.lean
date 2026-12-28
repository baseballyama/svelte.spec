/-
  Annex D.7 (SvelteSSR), work package 00-front-19: the axioms that its theorems use.
-/
import SvelteSSR.Pkg00Front19Examples

/-- info: 'SvelteSSR.Pkg00Front19.SnOK.more' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.SnOK.more

/-- info: 'SvelteSSR.Pkg00Front19.pass_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.pass_env

/-- info: 'SvelteSSR.Pkg00Front19.pass_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.pass_same

/-- info: 'SvelteSSR.Pkg00Front19.pass_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.pass_only

/-- info: 'SvelteSSR.Pkg00Front19.args_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.args_env

/-- info: 'SvelteSSR.Pkg00Front19.param_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.param_length

/-- info: 'SvelteSSR.Pkg00Front19.script_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.script_length

/-- info: 'SvelteSSR.Pkg00Front19.script_hooks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.script_hooks

/-- info: 'SvelteSSR.Pkg00Front19.script_grows' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.script_grows

/-- info: 'SvelteSSR.Pkg00Front19.lower_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.lower_ok

/-- info: 'SvelteSSR.Pkg00Front19.lower_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.lower_okL

/-- info: 'SvelteSSR.Pkg00Front19.app_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.app_ok

/-- info: 'SvelteSSR.Pkg00Front19.semA_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.semA_ok

/-- info: 'SvelteSSR.Pkg00Front19.semA_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.semA_okL

/-- info: 'SvelteSSR.Pkg00Front19.app_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.app_sem

/-- info: 'SvelteSSR.Pkg00Front19.view_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.view_lower

/-- info: 'SvelteSSR.Pkg00Front19.runs_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.runs_lower

/-- info: 'SvelteSSR.Pkg00Front19.hooks_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.hooks_quiet

/-- info: 'SvelteSSR.Pkg00Front19.lower_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.lower_quiet

/-- info: 'SvelteSSR.Pkg00Front19.lower_quietL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.lower_quietL

/-- info: 'SvelteSSR.Pkg00Front19.app_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.app_quiet

/-- info: 'SvelteSSR.Pkg00Front19.client_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.client_runs

/-- info: 'SvelteSSR.Pkg00Front19.client_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.client_dom

/-- info: 'SvelteSSR.Pkg00Front19.client_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.client_batch

/-- info: 'SvelteSSR.Pkg00Front19.hydrate_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.hydrate_runs

/-- info: 'SvelteSSR.Pkg00Front19.hydrate_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.hydrate_html

/-- info: 'SvelteSSR.Pkg00Front19.hydrate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.hydrate_spec

/-- info: 'SvelteSSR.Pkg00Front19.two_pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.two_pow

/-- info: 'SvelteSSR.Pkg00Front19.decode_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.decode_code

/-- info: 'SvelteSSR.Pkg00Front19.decode_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.decode_list

/-- info: 'SvelteSSR.Pkg00Front19.ofCode_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.ofCode_code

/-- info: 'SvelteSSR.Pkg00Front19.code_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.code_inj

/-- info: 'SvelteSSR.Pkg00Front19.one_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.one_key

/-- info: 'SvelteSSR.Pkg00Front19.each_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.each_one

/-- info: 'SvelteSSR.Pkg00Front19.sem_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.sem_key

/-- info: 'SvelteSSR.Pkg00Front19.sem_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.sem_dyn

/-- info: 'SvelteSSR.Pkg00Front19.dyn_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.dyn_dom

/-- info: 'SvelteSSR.Pkg00Front19.dyn_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.dyn_change

/-- info: 'SvelteSSR.Pkg00Front19.dyn_toggle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.dyn_toggle

/-- info: 'SvelteSSR.Pkg00Front19.sem_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.sem_const

/-- info: 'SvelteSSR.Pkg00Front19.render_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.render_dom

/-- info: 'SvelteSSR.Pkg00Front19.hooks_late' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.hooks_late

/-- info: 'SvelteSSR.Pkg00Front19.hook_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.hook_order

/-- info: 'SvelteSSR.Pkg00Front19.prefix_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.prefix_inj

/-- info: 'SvelteSSR.Pkg00Front19.script_tags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.script_tags

/-- info: 'SvelteSSR.Pkg00Front19.script_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.script_nodup

/-- info: 'SvelteSSR.Pkg00Front19.late_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.late_tags

/-- info: 'SvelteSSR.Pkg00Front19.late_tagsL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.late_tagsL

/-- info: 'SvelteSSR.Pkg00Front19.flat_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.flat_nodup

/-- info: 'SvelteSSR.Pkg00Front19.late_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.late_nodup

/-- info: 'SvelteSSR.Pkg00Front19.late_nodupL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.late_nodupL

/-- info: 'SvelteSSR.Pkg00Front19.queue_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.queue_perm

/-- info: 'SvelteSSR.Pkg00Front19.queue_permL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.queue_permL

/-- info: 'SvelteSSR.Pkg00Front19.queue_permI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.queue_permI

/-- info: 'SvelteSSR.Pkg00Front19.Known.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.Known.next

/-- info: 'SvelteSSR.Pkg00Front19.cells_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.cells_ver

/-- info: 'SvelteSSR.Pkg00Front19.same_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.same_value

/-- info: 'SvelteSSR.Pkg00Front19.known_touched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.known_touched

/-- info: 'SvelteSSR.Pkg00Front19.runActs_memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.runActs_memo

/-- info: 'SvelteSSR.Pkg00Front19.TurnW.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.TurnW.next

/-- info: 'SvelteSSR.Pkg00Front19.known_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.known_run

/-- info: 'SvelteSSR.Pkg00Front19.userEs_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.userEs_w

/-- info: 'SvelteSSR.Pkg00Front19.KnownAt.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.KnownAt.next

/-- info: 'SvelteSSR.Pkg00Front19.KnownAt.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.KnownAt.core

/-- info: 'SvelteSSR.Pkg00Front19.LeftW.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.LeftW.next

/-- info: 'SvelteSSR.Pkg00Front19.batch_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.batch_w

/-- info: 'SvelteSSR.Pkg00Front19.still_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.still_w

/-- info: 'SvelteSSR.Pkg00Front19.flush_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.flush_w

/-- info: 'SvelteSSR.Pkg00Front19.gone_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.gone_w

/-- info: 'SvelteSSR.Pkg00Front19.runs_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.runs_w

/-- info: 'SvelteSSR.Pkg00Front19.client_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.client_all

/-- info: 'SvelteSSR.Pkg00Front19.hydrate_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.hydrate_all

/-- info: 'SvelteSSR.Pkg00Front19.flush_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.flush_still

/-- info: 'SvelteSSR.Pkg00Front19.new_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.new_runs
