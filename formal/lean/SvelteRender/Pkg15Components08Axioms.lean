/-
  Annex D.6 (SvelteRender): axiom audit of the package 15-components-08, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg15Components08*.lean` is listed here, in file order.
-/
import SvelteRender.Pkg15Components08Command
import SvelteRender.Pkg15Components08Examples

/-- info: 'SvelteRender.Pkg15Components08.runs_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runs_append

/-- info: 'SvelteRender.Pkg15Components08.cleans_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.cleans_append

/-- info: 'SvelteRender.Pkg15Components08.hist_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.hist_append

/-- info: 'SvelteRender.Pkg15Components08.runs_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runs_zero

/-- info: 'SvelteRender.Pkg15Components08.cleans_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.cleans_zero

/-- info: 'SvelteRender.Pkg15Components08.cleans_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.cleans_pos

/-- info: 'SvelteRender.Pkg15Components08.runs_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runs_pos

/-- info: 'SvelteRender.Pkg15Components08.logOk_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.logOk_snoc

/-- info: 'SvelteRender.Pkg15Components08.Ops.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Ops.refl

/-- info: 'SvelteRender.Pkg15Components08.Ops.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Ops.trans

/-- info: 'SvelteRender.Pkg15Components08.hist_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.hist_nil

/-- info: 'SvelteRender.Pkg15Components08.val_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.val_set

/-- info: 'SvelteRender.Pkg15Components08.ver_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.ver_set

/-- info: 'SvelteRender.Pkg15Components08.hist_wrote' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.hist_wrote

/-- info: 'SvelteRender.Pkg15Components08.getElem?_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.getElem?_lt

/-- info: 'SvelteRender.Pkg15Components08.write_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.write_spec

/-- info: 'SvelteRender.Pkg15Components08.hist_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.hist_val

/-- info: 'SvelteRender.Pkg15Components08.runOp_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runOp_spec

/-- info: 'SvelteRender.Pkg15Components08.runOps_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runOps_spec

/-- info: 'SvelteRender.Pkg15Components08.want_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.want_lt

/-- info: 'SvelteRender.Pkg15Components08.want_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.want_append

/-- info: 'SvelteRender.Pkg15Components08.instEnv_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.instEnv_append

/-- info: 'SvelteRender.Pkg15Components08.SInv.ran_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.SInv.ran_lt

/-- info: 'SvelteRender.Pkg15Components08.SInv.clean_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.SInv.clean_lt

/-- info: 'SvelteRender.Pkg15Components08.vars_put' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.vars_put

/-- info: 'SvelteRender.Pkg15Components08.teardown_torn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.teardown_torn

/-- info: 'SvelteRender.Pkg15Components08.runs_clean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runs_clean

/-- info: 'SvelteRender.Pkg15Components08.cleans_clean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.cleans_clean

/-- info: 'SvelteRender.Pkg15Components08.runs_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runs_run

/-- info: 'SvelteRender.Pkg15Components08.cleans_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.cleans_run

/-- info: 'SvelteRender.Pkg15Components08.teardown_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.teardown_inv

/-- info: 'SvelteRender.Pkg15Components08.keyOk_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.keyOk_ext

/-- info: 'SvelteRender.Pkg15Components08.ops_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.ops_counts

/-- info: 'SvelteRender.Pkg15Components08.runOps_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runOps_inv

/-- info: 'SvelteRender.Pkg15Components08.Torn.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Torn.whole

/-- info: 'SvelteRender.Pkg15Components08.reads_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.reads_mem

/-- info: 'SvelteRender.Pkg15Components08.runUser_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runUser_spec

/-- info: 'SvelteRender.Pkg15Components08.isUser_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.isUser_append

/-- info: 'SvelteRender.Pkg15Components08.isUser_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.isUser_lt

/-- info: 'SvelteRender.Pkg15Components08.wfE_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.wfE_append

/-- info: 'SvelteRender.Pkg15Components08.wfEL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.wfEL_append

/-- info: 'SvelteRender.Pkg15Components08.wfS_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.wfS_append

/-- info: 'SvelteRender.Pkg15Components08.wfSL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.wfSL_append

/-- info: 'SvelteRender.Pkg15Components08.wfEL_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.wfEL_app

/-- info: 'SvelteRender.Pkg15Components08.wfSL_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.wfSL_app

/-- info: 'SvelteRender.Pkg15Components08.settledEL_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.settledEL_app

/-- info: 'SvelteRender.Pkg15Components08.settledSL_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.settledSL_app

/-- info: 'SvelteRender.Pkg15Components08.nodesEL_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesEL_app

/-- info: 'SvelteRender.Pkg15Components08.nodesSL_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesSL_app

/-- info: 'SvelteRender.Pkg15Components08.users_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.users_only

/-- info: 'SvelteRender.Pkg15Components08.Calm.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Calm.refl

/-- info: 'SvelteRender.Pkg15Components08.Calm.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Calm.trans

/-- info: 'SvelteRender.Pkg15Components08.ops_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.ops_calm

/-- info: 'SvelteRender.Pkg15Components08.instEnv_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.instEnv_ne

/-- info: 'SvelteRender.Pkg15Components08.hist_decl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.hist_decl

/-- info: 'SvelteRender.Pkg15Components08.declare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.declare_spec

/-- info: 'SvelteRender.Pkg15Components08.script_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.script_decl

/-- info: 'SvelteRender.Pkg15Components08.script_eff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.script_eff

/-- info: 'SvelteRender.Pkg15Components08.runScript_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runScript_spec

/-- info: 'SvelteRender.Pkg15Components08.Grown.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Grown.refl

/-- info: 'SvelteRender.Pkg15Components08.Grown.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Grown.trans

/-- info: 'SvelteRender.Pkg15Components08.Grown.le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Grown.le

/-- info: 'SvelteRender.Pkg15Components08.keyOk_made' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.keyOk_made

/-- info: 'SvelteRender.Pkg15Components08.sinv_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.sinv_ready

/-- info: 'SvelteRender.Pkg15Components08.getElem?_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.getElem?_snoc

/-- info: 'SvelteRender.Pkg15Components08.instEnv_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.instEnv_snoc

/-- info: 'SvelteRender.Pkg15Components08.deps_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.deps_append

/-- info: 'SvelteRender.Pkg15Components08.sinv_el' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.sinv_el

/-- info: 'SvelteRender.Pkg15Components08.sinv_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.sinv_inst

/-- info: 'SvelteRender.Pkg15Components08.dirEffs_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.dirEffs_mem

/-- info: 'SvelteRender.Pkg15Components08.dirEffs_users' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.dirEffs_users

/-- info: 'SvelteRender.Pkg15Components08.deferred_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.deferred_mem

/-- info: 'SvelteRender.Pkg15Components08.isUser_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.isUser_iff

/-- info: 'SvelteRender.Pkg15Components08.born_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.born_append

/-- info: 'SvelteRender.Pkg15Components08.instE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.instE_spec

/-- info: 'SvelteRender.Pkg15Components08.instL_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.instL_spec

/-- info: 'SvelteRender.Pkg15Components08.owns_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.owns_lt

/-- info: 'SvelteRender.Pkg15Components08.owns_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.owns_append

/-- info: 'SvelteRender.Pkg15Components08.direct_owns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.direct_owns

/-- info: 'SvelteRender.Pkg15Components08.direct_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.direct_append

/-- info: 'SvelteRender.Pkg15Components08.direct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.direct_spec

/-- info: 'SvelteRender.Pkg15Components08.owns_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.owns_spec

/-- info: 'SvelteRender.Pkg15Components08.SInv.owns_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.SInv.owns_old

/-- info: 'SvelteRender.Pkg15Components08.fitEL_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitEL_app

/-- info: 'SvelteRender.Pkg15Components08.fitSL_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitSL_app

/-- info: 'SvelteRender.Pkg15Components08.fitEL_users' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitEL_users

/-- info: 'SvelteRender.Pkg15Components08.fitE_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitE_mono

/-- info: 'SvelteRender.Pkg15Components08.fitEL_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitEL_mono

/-- info: 'SvelteRender.Pkg15Components08.fitS_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitS_mono

/-- info: 'SvelteRender.Pkg15Components08.fitSL_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitSL_mono

/-- info: 'SvelteRender.Pkg15Components08.fitE_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitE_append

/-- info: 'SvelteRender.Pkg15Components08.fitEL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitEL_append

/-- info: 'SvelteRender.Pkg15Components08.fitS_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitS_append

/-- info: 'SvelteRender.Pkg15Components08.fitSL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitSL_append

/-- info: 'SvelteRender.Pkg15Components08.fitE_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitE_owner

/-- info: 'SvelteRender.Pkg15Components08.fitEL_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitEL_owner

/-- info: 'SvelteRender.Pkg15Components08.fitS_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitS_owner

/-- info: 'SvelteRender.Pkg15Components08.fitSL_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitSL_owner

/-- info: 'SvelteRender.Pkg15Components08.fitE_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitE_direct

/-- info: 'SvelteRender.Pkg15Components08.fitEL_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitEL_direct

/-- info: 'SvelteRender.Pkg15Components08.fitS_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitS_direct

/-- info: 'SvelteRender.Pkg15Components08.fitSL_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitSL_direct

/-- info: 'SvelteRender.Pkg15Components08.Laid.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Laid.apart

/-- info: 'SvelteRender.Pkg15Components08.laid_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.laid_append

/-- info: 'SvelteRender.Pkg15Components08.comp_laid_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.comp_laid_of

/-- info: 'SvelteRender.Pkg15Components08.instE_laid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.instE_laid

/-- info: 'SvelteRender.Pkg15Components08.instL_laid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.instL_laid

/-- info: 'SvelteRender.Pkg15Components08.comp_laid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.comp_laid

/-- info: 'SvelteRender.Pkg15Components08.nodesE_fst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesE_fst

/-- info: 'SvelteRender.Pkg15Components08.nodesEL_fst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesEL_fst

/-- info: 'SvelteRender.Pkg15Components08.nodesS_fst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesS_fst

/-- info: 'SvelteRender.Pkg15Components08.nodesSL_fst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesSL_fst

/-- info: 'SvelteRender.Pkg15Components08.nodesE_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesE_false

/-- info: 'SvelteRender.Pkg15Components08.nodesEL_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesEL_false

/-- info: 'SvelteRender.Pkg15Components08.nodesS_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesS_false

/-- info: 'SvelteRender.Pkg15Components08.nodesSL_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodesSL_false

/-- info: 'SvelteRender.Pkg15Components08.mem_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.mem_ids

/-- info: 'SvelteRender.Pkg15Components08.ids_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.ids_append

/-- info: 'SvelteRender.Pkg15Components08.usersE_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.usersE_ok

/-- info: 'SvelteRender.Pkg15Components08.usersEL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.usersEL_ok

/-- info: 'SvelteRender.Pkg15Components08.usersS_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.usersS_ok

/-- info: 'SvelteRender.Pkg15Components08.usersSL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.usersSL_ok

/-- info: 'SvelteRender.Pkg15Components08.user_mem_users' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.user_mem_users

/-- info: 'SvelteRender.Pkg15Components08.want_user' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.want_user

/-- info: 'SvelteRender.Pkg15Components08.usersE_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.usersE_all

/-- info: 'SvelteRender.Pkg15Components08.usersEL_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.usersEL_all

/-- info: 'SvelteRender.Pkg15Components08.usersS_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.usersS_all

/-- info: 'SvelteRender.Pkg15Components08.usersSL_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.usersSL_all

/-- info: 'SvelteRender.Pkg15Components08.direct_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.direct_ge

/-- info: 'SvelteRender.Pkg15Components08.far_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.far_same

/-- info: 'SvelteRender.Pkg15Components08.Passed.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.refl

/-- info: 'SvelteRender.Pkg15Components08.Passed.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.trans

/-- info: 'SvelteRender.Pkg15Components08.Passed.le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.le

/-- info: 'SvelteRender.Pkg15Components08.New.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.New.refl

/-- info: 'SvelteRender.Pkg15Components08.New.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.New.trans

/-- info: 'SvelteRender.Pkg15Components08.New.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.New.append

/-- info: 'SvelteRender.Pkg15Components08.PassOk.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.PassOk.same

/-- info: 'SvelteRender.Pkg15Components08.PassOk.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.PassOk.seq

/-- info: 'SvelteRender.Pkg15Components08.PassOk.andThen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.PassOk.andThen

/-- info: 'SvelteRender.Pkg15Components08.Passed.apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.apart

/-- info: 'SvelteRender.Pkg15Components08.Passed.fitS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.fitS

/-- info: 'SvelteRender.Pkg15Components08.Passed.fitSL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.fitSL

/-- info: 'SvelteRender.Pkg15Components08.Passed.fitEL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.fitEL

/-- info: 'SvelteRender.Pkg15Components08.Passed.fitE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.fitE

/-- info: 'SvelteRender.Pkg15Components08.Sep.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Sep.left

/-- info: 'SvelteRender.Pkg15Components08.Sep.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Sep.right

/-- info: 'SvelteRender.Pkg15Components08.Passed.sep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.sep

/-- info: 'SvelteRender.Pkg15Components08.sep_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.sep_of

/-- info: 'SvelteRender.Pkg15Components08.sep_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.sep_next

/-- info: 'SvelteRender.Pkg15Components08.sep_prev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.sep_prev

/-- info: 'SvelteRender.Pkg15Components08.lt_around' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.lt_around

/-- info: 'SvelteRender.Pkg15Components08.sep_kids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.sep_kids

/-- info: 'SvelteRender.Pkg15Components08.tearAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.tearAll

/-- info: 'SvelteRender.Pkg15Components08.destroy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.destroy_spec

/-- info: 'SvelteRender.Pkg15Components08.mem_visible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.mem_visible

/-- info: 'SvelteRender.Pkg15Components08.create_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.create_spec

/-- info: 'SvelteRender.Pkg15Components08.insert_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.insert_spec

/-- info: 'SvelteRender.Pkg15Components08.newSub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.newSub_spec

/-- info: 'SvelteRender.Pkg15Components08.passEL_users' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.passEL_users

/-- info: 'SvelteRender.Pkg15Components08.Passed.wfE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.wfE

/-- info: 'SvelteRender.Pkg15Components08.Passed.wfEL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.wfEL

/-- info: 'SvelteRender.Pkg15Components08.Passed.wfS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.wfS

/-- info: 'SvelteRender.Pkg15Components08.Passed.wfSL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Passed.wfSL

/-- info: 'SvelteRender.Pkg15Components08.wfS_kids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.wfS_kids

/-- info: 'SvelteRender.Pkg15Components08.passOk_ns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.passOk_ns

/-- info: 'SvelteRender.Pkg15Components08.fitS_kids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.fitS_kids

/-- info: 'SvelteRender.Pkg15Components08.passE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.passE_spec

/-- info: 'SvelteRender.Pkg15Components08.passEL_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.passEL_spec

/-- info: 'SvelteRender.Pkg15Components08.passS_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.passS_spec

/-- info: 'SvelteRender.Pkg15Components08.passSL_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.passSL_spec

/-- info: 'SvelteRender.Pkg15Components08.run_ti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.run_ti

/-- info: 'SvelteRender.Pkg15Components08.Mono.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Mono.refl

/-- info: 'SvelteRender.Pkg15Components08.Mono.le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Mono.le

/-- info: 'SvelteRender.Pkg15Components08.Mono.gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Mono.gone

/-- info: 'SvelteRender.Pkg15Components08.Mono.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Mono.trans

/-- info: 'SvelteRender.Pkg15Components08.PassOk.world' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.PassOk.world

/-- info: 'SvelteRender.Pkg15Components08.passR_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.passR_spec

/-- info: 'SvelteRender.Pkg15Components08.World.pass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.World.pass_spec

/-- info: 'SvelteRender.Pkg15Components08.unmountR_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.unmountR_spec

/-- info: 'SvelteRender.Pkg15Components08.mount_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.mount_spec

/-- info: 'SvelteRender.Pkg15Components08.unmount_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.unmount_spec

/-- info: 'SvelteRender.Pkg15Components08.act_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.act_spec

/-- info: 'SvelteRender.Pkg15Components08.whole_of_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.whole_of_doc

/-- info: 'SvelteRender.Pkg15Components08.runOne_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runOne_spec

/-- info: 'SvelteRender.Pkg15Components08.runAll_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runAll_spec

/-- info: 'SvelteRender.Pkg15Components08.user_mem_active' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.user_mem_active

/-- info: 'SvelteRender.Pkg15Components08.activeE_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.activeE_ok

/-- info: 'SvelteRender.Pkg15Components08.activeEL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.activeEL_ok

/-- info: 'SvelteRender.Pkg15Components08.activeS_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.activeS_ok

/-- info: 'SvelteRender.Pkg15Components08.activeSL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.activeSL_ok

/-- info: 'SvelteRender.Pkg15Components08.activeE_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.activeE_all

/-- info: 'SvelteRender.Pkg15Components08.activeEL_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.activeEL_all

/-- info: 'SvelteRender.Pkg15Components08.activeS_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.activeS_all

/-- info: 'SvelteRender.Pkg15Components08.activeSL_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.activeSL_all

/-- info: 'SvelteRender.Pkg15Components08.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.round_spec

/-- info: 'SvelteRender.Pkg15Components08.flush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.flush_spec

/-- info: 'SvelteRender.Pkg15Components08.step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.step_spec

/-- info: 'SvelteRender.Pkg15Components08.later_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.later_spec

/-- info: 'SvelteRender.Pkg15Components08.empty_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.empty_ok

/-- info: 'SvelteRender.Pkg15Components08.reach_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.reach_ok

/-- info: 'SvelteRender.Pkg15Components08.IsOnMount.want' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.IsOnMount.want

/-- info: 'SvelteRender.Pkg15Components08.IsOnDestroy.want' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.IsOnDestroy.want

/-- info: 'SvelteRender.Pkg15Components08.runs_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runs_le_one

/-- info: 'SvelteRender.Pkg15Components08.cleans_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.cleans_eq

/-- info: 'SvelteRender.Pkg15Components08.want_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.want_later

/-- info: 'SvelteRender.Pkg15Components08.reach_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.reach_later

/-- info: 'SvelteRender.Pkg15Components08.runs_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.runs_mono

/-- info: 'SvelteRender.Pkg15Components08.flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.flush_runs

/-- info: 'SvelteRender.Pkg15Components08.only_flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.only_flush_runs

/-- info: 'SvelteRender.Pkg15Components08.gone_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.gone_forever

/-- info: 'SvelteRender.Pkg15Components08.onMount_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.onMount_runs

/-- info: 'SvelteRender.Pkg15Components08.callback_in_document' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.callback_in_document

/-- info: 'SvelteRender.Pkg15Components08.nodes_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.nodes_together

/-- info: 'SvelteRender.Pkg15Components08.mount_defers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.mount_defers

/-- info: 'SvelteRender.Pkg15Components08.mount_flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.mount_flush_runs

/-- info: 'SvelteRender.Pkg15Components08.onMount_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.onMount_once

/-- info: 'SvelteRender.Pkg15Components08.onMount_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.onMount_stays

/-- info: 'SvelteRender.Pkg15Components08.never_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.never_called

/-- info: 'SvelteRender.Pkg15Components08.not_run_not_cleaned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.not_run_not_cleaned

/-- info: 'SvelteRender.Pkg15Components08.Unflushed.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Unflushed.later

/-- info: 'SvelteRender.Pkg15Components08.unflushed_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.unflushed_runs

/-- info: 'SvelteRender.Pkg15Components08.destroyed_before_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.destroyed_before_flush

/-- info: 'SvelteRender.Pkg15Components08.onMount_cleanup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.onMount_cleanup

/-- info: 'SvelteRender.Pkg15Components08.onDestroy_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.onDestroy_once

/-- info: 'SvelteRender.Pkg15Components08.called_after_removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.called_after_removal

/-- info: 'SvelteRender.Pkg15Components08.destroy_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.destroy_order

/-- info: 'SvelteRender.Pkg15Components08.own_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.own_state

/-- info: 'SvelteRender.Pkg15Components08.own_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.own_reads

/-- info: 'SvelteRender.Pkg15Components08.own_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.own_sources

/-- info: 'SvelteRender.Pkg15Components08.writes_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.writes_own

/-- info: 'SvelteRender.Pkg15Components08.reruns_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.reruns_own

/-- info: 'SvelteRender.Pkg15Components08.own_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.own_effects

/-- info: 'SvelteRender.Pkg15Components08.Examples.ended' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.ended

/-- info: 'SvelteRender.Pkg15Components08.Examples.mounted_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.mounted_reach

/-- info: 'SvelteRender.Pkg15Components08.Examples.mounted_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.mounted_flush

/-- info: 'SvelteRender.Pkg15Components08.Examples.flushed_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.flushed_reach

/-- info: 'SvelteRender.Pkg15Components08.Examples.hidden_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.hidden_later

/-- info: 'SvelteRender.Pkg15Components08.Examples.finished_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.finished_later

/-- info: 'SvelteRender.Pkg15Components08.Examples.dropped_unflushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.dropped_unflushed

/-- info: 'SvelteRender.Pkg15Components08.Examples.isStmt_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.isStmt_iff

/-- info: 'SvelteRender.Pkg15Components08.Examples.isOnMount_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.isOnMount_of

/-- info: 'SvelteRender.Pkg15Components08.Examples.isOnMount_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.isOnMount_nil

/-- info: 'SvelteRender.Pkg15Components08.Examples.isOnDestroy_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components08.Examples.isOnDestroy_of
