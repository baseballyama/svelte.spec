/-
  Annex D.7 (SvelteSSR), work package 00-front-28: the axioms that its theorems use.
-/
import SvelteSSR.Pkg00Front28Examples

/-- info: 'SvelteSSR.Pkg00Front28.Del.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Del.refl

/-- info: 'SvelteSSR.Pkg00Front28.Del.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Del.trans

/-- info: 'SvelteSSR.Pkg00Front28.Del.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Del.mem

/-- info: 'SvelteSSR.Pkg00Front28.Del.filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Del.filter

/-- info: 'SvelteSSR.Pkg00Front28.Del.erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Del.erase

/-- info: 'SvelteSSR.Pkg00Front28.addAll_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.addAll_nil

/-- info: 'SvelteSSR.Pkg00Front28.addAll_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.addAll_app

/-- info: 'SvelteSSR.Pkg00Front28.addTo_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.addTo_all

/-- info: 'SvelteSSR.Pkg00Front28.Adds.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Adds.refl

/-- info: 'SvelteSSR.Pkg00Front28.Adds.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Adds.trans

/-- info: 'SvelteSSR.Pkg00Front28.mem_addAll' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.mem_addAll

/-- info: 'SvelteSSR.Pkg00Front28.addAll_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.addAll_mem

/-- info: 'SvelteSSR.Pkg00Front28.keys_addAll' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.keys_addAll

/-- info: 'SvelteSSR.Pkg00Front28.At.adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.adds

/-- info: 'SvelteSSR.Pkg00Front28.At.cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.cur

/-- info: 'SvelteSSR.Pkg00Front28.At.opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.opens

/-- info: 'SvelteSSR.Pkg00Front28.oneOf_tmpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.oneOf_tmpl

/-- info: 'SvelteSSR.Pkg00Front28.modeT_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.modeT_cons

/-- info: 'SvelteSSR.Pkg00Front28.mode_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.mode_free

/-- info: 'SvelteSSR.Pkg00Front28.modeOf_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.modeOf_cons

/-- info: 'SvelteSSR.Pkg00Front28.At.mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.mode

/-- info: 'SvelteSSR.Pkg00Front28.any_dropLast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.any_dropLast

/-- info: 'SvelteSSR.Pkg00Front28.At.inTmpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.inTmpl

/-- info: 'SvelteSSR.Pkg00Front28.At.recon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.recon

/-- info: 'SvelteSSR.Pkg00Front28.At.curAttrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.curAttrs

/-- info: 'SvelteSSR.Pkg00Front28.At.shutP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.shutP

/-- info: 'SvelteSSR.Pkg00Front28.feed_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.feed_text

/-- info: 'SvelteSSR.Pkg00Front28.feed_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.feed_only

/-- info: 'SvelteSSR.Pkg00Front28.text_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.text_all

/-- info: 'SvelteSSR.Pkg00Front28.text_node' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.text_node

/-- info: 'SvelteSSR.Pkg00Front28.isIn_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.isIn_mem

/-- info: 'SvelteSSR.Pkg00Front28.cls_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.cls_mem

/-- info: 'SvelteSSR.Pkg00Front28.other_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.other_not

/-- info: 'SvelteSSR.Pkg00Front28.isIn_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.isIn_no

/-- info: 'SvelteSSR.Pkg00Front28.At.push_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.push_name

/-- info: 'SvelteSSR.Pkg00Front28.scan_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.scan_none

/-- info: 'SvelteSSR.Pkg00Front28.At.find_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.find_none

/-- info: 'SvelteSSR.Pkg00Front28.popUp_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.popUp_id

/-- info: 'SvelteSSR.Pkg00Front28.popUp_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.popUp_nil

/-- info: 'SvelteSSR.Pkg00Front28.At.popUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.popUp

/-- info: 'SvelteSSR.Pkg00Front28.At.implied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.At.implied

/-- info: 'SvelteSSR.Pkg00Front28.table_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.table_names

/-- info: 'SvelteSSR.Pkg00Front28.body_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.body_start

/-- info: 'SvelteSSR.Pkg00Front28.body_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.body_ok

/-- info: 'SvelteSSR.Pkg00Front28.lower_svg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.lower_svg

/-- info: 'SvelteSSR.Pkg00Front28.lower_math' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.lower_math

/-- info: 'SvelteSSR.Pkg00Front28.start_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.start_ok

/-- info: 'SvelteSSR.Pkg00Front28.start_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.start_self

/-- info: 'SvelteSSR.Pkg00Front28.opened_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.opened_stk

/-- info: 'SvelteSSR.Pkg00Front28.ark' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.ark

/-- info: 'SvelteSSR.Pkg00Front28.opened_afl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.opened_afl

/-- info: 'SvelteSSR.Pkg00Front28.form_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.form_name

/-- info: 'SvelteSSR.Pkg00Front28.opened_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.opened_form

/-- info: 'SvelteSSR.Pkg00Front28.okStart_tmpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.okStart_tmpl

/-- info: 'SvelteSSR.Pkg00Front28.open_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.open_at

/-- info: 'SvelteSSR.Pkg00Front28.scan_head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.scan_head

/-- info: 'SvelteSSR.Pkg00Front28.popTo_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.popTo_head

/-- info: 'SvelteSSR.Pkg00Front28.shut_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.shut_head

/-- info: 'SvelteSSR.Pkg00Front28.bodily_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.bodily_cons

/-- info: 'SvelteSSR.Pkg00Front28.body_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.body_end

/-- info: 'SvelteSSR.Pkg00Front28.isId_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.isId_no

/-- info: 'SvelteSSR.Pkg00Front28.inside_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.inside_of

/-- info: 'SvelteSSR.Pkg00Front28.pop_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.pop_stk

/-- info: 'SvelteSSR.Pkg00Front28.at_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.at_stk

/-- info: 'SvelteSSR.Pkg00Front28.inside_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.inside_opens

/-- info: 'SvelteSSR.Pkg00Front28.closed_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.closed_plain

/-- info: 'SvelteSSR.Pkg00Front28.del_mark' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.del_mark

/-- info: 'SvelteSSR.Pkg00Front28.closed_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.closed_mark

/-- info: 'SvelteSSR.Pkg00Front28.closed_fmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.closed_fmt

/-- info: 'SvelteSSR.Pkg00Front28.okStart_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.okStart_html

/-- info: 'SvelteSSR.Pkg00Front28.scan_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.scan_sel

/-- info: 'SvelteSSR.Pkg00Front28.finish_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.finish_ok

/-- info: 'SvelteSSR.Pkg00Front28.go_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.go_append

/-- info: 'SvelteSSR.Pkg00Front28.quiet_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_cons

/-- info: 'SvelteSSR.Pkg00Front28.quiet_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_app

/-- info: 'SvelteSSR.Pkg00Front28.go_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.go_steps

/-- info: 'SvelteSSR.Pkg00Front28.quiet_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_refs

/-- info: 'SvelteSSR.Pkg00Front28.quiet_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_text

/-- info: 'SvelteSSR.Pkg00Front28.quiet_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_value

/-- info: 'SvelteSSR.Pkg00Front28.quiet_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_still

/-- info: 'SvelteSSR.Pkg00Front28.quiet_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_name

/-- info: 'SvelteSSR.Pkg00Front28.quiet_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_comment

/-- info: 'SvelteSSR.Pkg00Front28.quiet_comment0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_comment0

/-- info: 'SvelteSSR.Pkg00Front28.quiet_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_end

/-- info: 'SvelteSSR.Pkg00Front28.keyChar_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.keyChar_facts

/-- info: 'SvelteSSR.Pkg00Front28.read_key' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.read_key

/-- info: 'SvelteSSR.Pkg00Front28.quiet_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_key

/-- info: 'SvelteSSR.Pkg00Front28.read_attr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.read_attr

/-- info: 'SvelteSSR.Pkg00Front28.quiet_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_attr

/-- info: 'SvelteSSR.Pkg00Front28.quiet_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_space

/-- info: 'SvelteSSR.Pkg00Front28.quiet_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.quiet_attrs

/-- info: 'SvelteSSR.Pkg00Front28.read_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.read_attrs

/-- info: 'SvelteSSR.Pkg00Front28.fine_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.fine_facts

/-- info: 'SvelteSSR.Pkg00Front28.go_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.go_open

/-- info: 'SvelteSSR.Pkg00Front28.go_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.go_close

/-- info: 'SvelteSSR.Pkg00Front28.rc_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.rc_text

/-- info: 'SvelteSSR.Pkg00Front28.only_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.only_text

/-- info: 'SvelteSSR.Pkg00Front28.ser_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.ser_append

/-- info: 'SvelteSSR.Pkg00Front28.Reads.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.nil

/-- info: 'SvelteSSR.Pkg00Front28.onText_adds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.onText_adds

/-- info: 'SvelteSSR.Pkg00Front28.starts_lf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.starts_lf

/-- info: 'SvelteSSR.Pkg00Front28.Reads.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.append

/-- info: 'SvelteSSR.Pkg00Front28.Reads.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.cons

/-- info: 'SvelteSSR.Pkg00Front28.ser_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.ser_one

/-- info: 'SvelteSSR.Pkg00Front28.feed_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.feed_all

/-- info: 'SvelteSSR.Pkg00Front28.Reads.text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.text

/-- info: 'SvelteSSR.Pkg00Front28.flush_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.flush_id

/-- info: 'SvelteSSR.Pkg00Front28.Reads.comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.comment

/-- info: 'SvelteSSR.Pkg00Front28.feed_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.feed_start

/-- info: 'SvelteSSR.Pkg00Front28.feed_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.feed_tag

/-- info: 'SvelteSSR.Pkg00Front28.feed_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.feed_open

/-- info: 'SvelteSSR.Pkg00Front28.okStart_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.okStart_plain

/-- info: 'SvelteSSR.Pkg00Front28.cr_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.cr_open

/-- info: 'SvelteSSR.Pkg00Front28.Reads.void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.void

/-- info: 'SvelteSSR.Pkg00Front28.Reads.el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.el

/-- info: 'SvelteSSR.Pkg00Front28.cr_ref' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.cr_ref

/-- info: 'SvelteSSR.Pkg00Front28.raw_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.raw_end

/-- info: 'SvelteSSR.Pkg00Front28.rc_title' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.rc_title

/-- info: 'SvelteSSR.Pkg00Front28.rc_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.rc_area

/-- info: 'SvelteSSR.Pkg00Front28.rc_area0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.rc_area0

/-- info: 'SvelteSSR.Pkg00Front28.esc_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.esc_cons

/-- info: 'SvelteSSR.Pkg00Front28.only_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.only_names

/-- info: 'SvelteSSR.Pkg00Front28.only_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.only_content

/-- info: 'SvelteSSR.Pkg00Front28.cr_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.cr_only

/-- info: 'SvelteSSR.Pkg00Front28.Reads.only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.only

/-- info: 'SvelteSSR.Pkg00Front28.empty_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.empty_html

/-- info: 'SvelteSSR.Pkg00Front28.only_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.only_html

/-- info: 'SvelteSSR.Pkg00Front28.okN_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.okN_reads

/-- info: 'SvelteSSR.Pkg00Front28.okL_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.okL_reads

/-- info: 'SvelteSSR.Pkg00Front28.after_tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.after_tame

/-- info: 'SvelteSSR.Pkg00Front28.eatText_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.eatText_ok

/-- info: 'SvelteSSR.Pkg00Front28.fine_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.fine_plain

/-- info: 'SvelteSSR.Pkg00Front28.eatN_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.eatN_ok

/-- info: 'SvelteSSR.Pkg00Front28.eatL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.eatL_ok

/-- info: 'SvelteSSR.Pkg00Front28.isData_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.isData_eq

/-- info: 'SvelteSSR.Pkg00Front28.lex_fo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.lex_fo

/-- info: 'SvelteSSR.Pkg00Front28.go_lexes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.go_lexes

/-- info: 'SvelteSSR.Pkg00Front28.Reads.html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.html

/-- info: 'SvelteSSR.Pkg00Front28.closeStk_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.closeStk_one

/-- info: 'SvelteSSR.Pkg00Front28.Reads.parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.parse

/-- info: 'SvelteSSR.Pkg00Front28.Abs.clean_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Abs.clean_of

/-- info: 'SvelteSSR.Pkg00Front28.fins_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.fins_mem

/-- info: 'SvelteSSR.Pkg00Front28.join_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.join_mem

/-- info: 'SvelteSSR.Pkg00Front28.cut_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.cut_sub

/-- info: 'SvelteSSR.Pkg00Front28.noNul_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.noNul_kept

/-- info: 'SvelteSSR.Pkg00Front28.noNul_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.noNul_decl

/-- info: 'SvelteSSR.Pkg00Front28.app_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.app_keeps

/-- info: 'SvelteSSR.Pkg00Front28.nth_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.nth_cases

/-- info: 'SvelteSSR.Pkg00Front28.two_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.two_mem

/-- info: 'SvelteSSR.Pkg00Front28.abs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.abs_ok

/-- info: 'SvelteSSR.Pkg00Front28.safe_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.safe_empty

/-- info: 'SvelteSSR.Pkg00Front28.Safe.put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Safe.put

/-- info: 'SvelteSSR.Pkg00Front28.op_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.op_safe

/-- info: 'SvelteSSR.Pkg00Front28.unV_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.unV_app

/-- info: 'SvelteSSR.Pkg00Front28.ev_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.ev_safe

/-- info: 'SvelteSSR.Pkg00Front28.chk_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.chk_safe

/-- info: 'SvelteSSR.Pkg00Front28.bring_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.bring_safe

/-- info: 'SvelteSSR.Pkg00Front28.subs_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.subs_safe

/-- info: 'SvelteSSR.Pkg00Front28.run_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.run_safe

/-- info: 'SvelteSSR.Pkg00Front28.run_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.run_abs

/-- info: 'SvelteSSR.Pkg00Front28.Knows.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Knows.nil

/-- info: 'SvelteSSR.Pkg00Front28.Knows.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Knows.snoc

/-- info: 'SvelteSSR.Pkg00Front28.close_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.close_html

/-- info: 'SvelteSSR.Pkg00Front28.Knows.props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Knows.props

/-- info: 'SvelteSSR.Pkg00Front28.orNone_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.orNone_mem

/-- info: 'SvelteSSR.Pkg00Front28.AgreeS.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.AgreeS.head

/-- info: 'SvelteSSR.Pkg00Front28.AgreeS.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.AgreeS.tail

/-- info: 'SvelteSSR.Pkg00Front28.Knows.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Knows.bind

/-- info: 'SvelteSSR.Pkg00Front28.Knows.script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Knows.script

/-- info: 'SvelteSSR.Pkg00Front28.runFn_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.runFn_safe

/-- info: 'SvelteSSR.Pkg00Front28.runSc_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.runSc_safe

/-- info: 'SvelteSSR.Pkg00Front28.items_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.items_mem

/-- info: 'SvelteSSR.Pkg00Front28.Knows.item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Knows.item

/-- info: 'SvelteSSR.Pkg00Front28.putVar_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.putVar_safe

/-- info: 'SvelteSSR.Pkg00Front28.AgreeL.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.AgreeL.head

/-- info: 'SvelteSSR.Pkg00Front28.AgreeL.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.AgreeL.tail

/-- info: 'SvelteSSR.Pkg00Front28.Agree.el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Agree.el

/-- info: 'SvelteSSR.Pkg00Front28.Agree.ifT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Agree.ifT

/-- info: 'SvelteSSR.Pkg00Front28.Agree.ifF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Agree.ifF

/-- info: 'SvelteSSR.Pkg00Front28.Agree.each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Agree.each

/-- info: 'SvelteSSR.Pkg00Front28.Agree.script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Agree.script

/-- info: 'SvelteSSR.Pkg00Front28.Agree.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Agree.body

/-- info: 'SvelteSSR.Pkg00Front28.agree_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.agree_decl

/-- info: 'SvelteSSR.Pkg00Front28.safe_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.safe_decl

/-- info: 'SvelteSSR.Pkg00Front28.sview_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.sview_append

/-- info: 'SvelteSSR.Pkg00Front28.view_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.view_append

/-- info: 'SvelteSSR.Pkg00Front28.titles_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.titles_append

/-- info: 'SvelteSSR.Pkg00Front28.attr_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.attr_open

/-- info: 'SvelteSSR.Pkg00Front28.fix_viewN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.fix_viewN

/-- info: 'SvelteSSR.Pkg00Front28.fix_viewL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.fix_viewL

/-- info: 'SvelteSSR.Pkg00Front28.open_titlesN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.open_titlesN

/-- info: 'SvelteSSR.Pkg00Front28.open_titlesL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.open_titlesL

/-- info: 'SvelteSSR.Pkg00Front28.Reads.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Reads.after

/-- info: 'SvelteSSR.Pkg00Front28.ends_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.ends_append

/-- info: 'SvelteSSR.Pkg00Front28.ends_after' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.ends_after

/-- info: 'SvelteSSR.Pkg00Front28.Fine.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Fine.nil

/-- info: 'SvelteSSR.Pkg00Front28.Fine.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Fine.append

/-- info: 'SvelteSSR.Pkg00Front28.Fine.comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Fine.comment

/-- info: 'SvelteSSR.Pkg00Front28.Fine.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Fine.root

/-- info: 'SvelteSSR.Pkg00Front28.Fine.blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Fine.blk

/-- info: 'SvelteSSR.Pkg00Front28.Fine.text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Fine.text

/-- info: 'SvelteSSR.Pkg00Front28.Fine.html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Fine.html

/-- info: 'SvelteSSR.Pkg00Front28.eff_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.eff_any

/-- info: 'SvelteSSR.Pkg00Front28.eff_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.eff_mem

/-- info: 'SvelteSSR.Pkg00Front28.out_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.out_names

/-- info: 'SvelteSSR.Pkg00Front28.out_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.out_values

/-- info: 'SvelteSSR.Pkg00Front28.newAs_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.newAs_abs

/-- info: 'SvelteSSR.Pkg00Front28.attrs_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.attrs_fine

/-- info: 'SvelteSSR.Pkg00Front28.leaf_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.leaf_plain

/-- info: 'SvelteSSR.Pkg00Front28.name_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.name_known

/-- info: 'SvelteSSR.Pkg00Front28.Fine.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Fine.keys

/-- info: 'SvelteSSR.Pkg00Front28.live_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.live_leaf

/-- info: 'SvelteSSR.Pkg00Front28.pieces_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.pieces_leaf

/-- info: 'SvelteSSR.Pkg00Front28.texts_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.texts_same

/-- info: 'SvelteSSR.Pkg00Front28.srv_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.srv_fine

/-- info: 'SvelteSSR.Pkg00Front28.srvL_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.srvL_fine

/-- info: 'SvelteSSR.Pkg00Front28.app_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.app_fine

/-- info: 'SvelteSSR.Pkg00Front28.read_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.read_body

/-- info: 'SvelteSSR.Pkg00Front28.read_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.read_head

/-- info: 'SvelteSSR.Pkg00Front28.adopted_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.adopted_runs

/-- info: 'SvelteSSR.Pkg00Front28.hydrate_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.hydrate_reads

/-- info: 'SvelteSSR.Pkg00Front28.recover_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.recover_ok

/-- info: 'SvelteSSR.Pkg00Front28.new_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.new_shows

/-- info: 'SvelteSSR.Pkg00Front28.new_showsL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.new_showsL

/-- info: 'SvelteSSR.Pkg00Front28.make_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.make_shows

/-- info: 'SvelteSSR.Pkg00Front28.shut_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.shut_some

/-- info: 'SvelteSSR.Pkg00Front28.shut_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.shut_shows

/-- info: 'SvelteSSR.Pkg00Front28.shows_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.shows_append

/-- info: 'SvelteSSR.Pkg00Front28.repair_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repair_dom

/-- info: 'SvelteSSR.Pkg00Front28.repairL_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repairL_dom

/-- info: 'SvelteSSR.Pkg00Front28.repairI_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repairI_dom

/-- info: 'SvelteSSR.Pkg00Front28.Emb.reflS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Emb.reflS

/-- info: 'SvelteSSR.Pkg00Front28.Emb.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Emb.refl

/-- info: 'SvelteSSR.Pkg00Front28.Emb.none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Emb.none

/-- info: 'SvelteSSR.Pkg00Front28.Emb.append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Emb.append

/-- info: 'SvelteSSR.Pkg00Front28.Holds.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Holds.keep

/-- info: 'SvelteSSR.Pkg00Front28.Holds.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Holds.append

/-- info: 'SvelteSSR.Pkg00Front28.new_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.new_old

/-- info: 'SvelteSSR.Pkg00Front28.new_oldL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.new_oldL

/-- info: 'SvelteSSR.Pkg00Front28.make_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.make_holds

/-- info: 'SvelteSSR.Pkg00Front28.skip_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.skip_some

/-- info: 'SvelteSSR.Pkg00Front28.claimed_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.claimed_old

/-- info: 'SvelteSSR.Pkg00Front28.between_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.between_holds

/-- info: 'SvelteSSR.Pkg00Front28.shut_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.shut_holds

/-- info: 'SvelteSSR.Pkg00Front28.repair_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repair_holds

/-- info: 'SvelteSSR.Pkg00Front28.repairL_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repairL_holds

/-- info: 'SvelteSSR.Pkg00Front28.repairI_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repairI_holds

/-- info: 'SvelteSSR.Pkg00Front28.if_repaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.if_repaired

/-- info: 'SvelteSSR.Pkg00Front28.repaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repaired

/-- info: 'SvelteSSR.Pkg00Front28.slot_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.slot_shows

/-- info: 'SvelteSSR.Pkg00Front28.hold_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.hold_same

/-- info: 'SvelteSSR.Pkg00Front28.hold_sameL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.hold_sameL

/-- info: 'SvelteSSR.Pkg00Front28.openL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.openL_append

/-- info: 'SvelteSSR.Pkg00Front28.Bare.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Bare.append

/-- info: 'SvelteSSR.Pkg00Front28.Bare.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Bare.nil

/-- info: 'SvelteSSR.Pkg00Front28.Bare.comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Bare.comment

/-- info: 'SvelteSSR.Pkg00Front28.Bare.text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Bare.text

/-- info: 'SvelteSSR.Pkg00Front28.Bare.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Bare.root

/-- info: 'SvelteSSR.Pkg00Front28.Bare.blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Bare.blk

/-- info: 'SvelteSSR.Pkg00Front28.Bare.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Bare.keys

/-- info: 'SvelteSSR.Pkg00Front28.as_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.as_bare

/-- info: 'SvelteSSR.Pkg00Front28.srv_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.srv_open

/-- info: 'SvelteSSR.Pkg00Front28.srvL_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.srvL_open

/-- info: 'SvelteSSR.Pkg00Front28.read_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.read_render

/-- info: 'SvelteSSR.Pkg00Front28.look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.look

/-- info: 'SvelteSSR.Pkg00Front28.scan_no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.scan_no

/-- info: 'SvelteSSR.Pkg00Front28.no_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.no_ancestor

/-- info: 'SvelteSSR.Pkg00Front28.keys_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.keys_not

/-- info: 'SvelteSSR.Pkg00Front28.keys_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.keys_none

/-- info: 'SvelteSSR.Pkg00Front28.name_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.name_in

/-- info: 'SvelteSSR.Pkg00Front28.accepted_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.accepted_starts

/-- info: 'SvelteSSR.Pkg00Front28.accepted_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.accepted_rows

/-- info: 'SvelteSSR.Pkg00Front28.rows_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.rows_valid

/-- info: 'SvelteSSR.Pkg00Front28.no_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.no_row

/-- info: 'SvelteSSR.Pkg00Front28.rejected_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.rejected_child

/-- info: 'SvelteSSR.Pkg00Front28.claim_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.claim_ne

/-- info: 'SvelteSSR.Pkg00Front28.open_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.open_close

/-- info: 'SvelteSSR.Pkg00Front28.between_close' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.between_close

/-- info: 'SvelteSSR.Pkg00Front28.shut_close' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.shut_close

/-- info: 'SvelteSSR.Pkg00Front28.repair_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repair_close

/-- info: 'SvelteSSR.Pkg00Front28.repairL_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repairL_close

/-- info: 'SvelteSSR.Pkg00Front28.item_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.item_close

/-- info: 'SvelteSSR.Pkg00Front28.item_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.item_glue

/-- info: 'SvelteSSR.Pkg00Front28.items_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.items_more

/-- info: 'SvelteSSR.Pkg00Front28.items_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.items_all

/-- info: 'SvelteSSR.Pkg00Front28.skip_close' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.skip_close

/-- info: 'SvelteSSR.Pkg00Front28.each_repaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.each_repaired

/-- info: 'SvelteSSR.Pkg00Front28.isItem_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.isItem_map

/-- info: 'SvelteSSR.Pkg00Front28.all_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.all_map

/-- info: 'SvelteSSR.Pkg00Front28.tidy_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.tidy_map

/-- info: 'SvelteSSR.Pkg00Front28.tidy_mapL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.tidy_mapL

/-- info: 'SvelteSSR.Pkg00Front28.tidy_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.tidy_keys

/-- info: 'SvelteSSR.Pkg00Front28.tidy_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.tidy_inst

/-- info: 'SvelteSSR.Pkg00Front28.tidy_instL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.tidy_instL

/-- info: 'SvelteSSR.Pkg00Front28.skip_claim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.skip_claim

/-- info: 'SvelteSSR.Pkg00Front28.between_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.between_mono

/-- info: 'SvelteSSR.Pkg00Front28.between_shut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.between_shut

/-- info: 'SvelteSSR.Pkg00Front28.repair_adopt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repair_adopt

/-- info: 'SvelteSSR.Pkg00Front28.repairL_adopt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repairL_adopt

/-- info: 'SvelteSSR.Pkg00Front28.Mild.nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Mild.nil

/-- info: 'SvelteSSR.Pkg00Front28.Mild.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.Mild.append

/-- info: 'SvelteSSR.Pkg00Front28.mendW_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.mendW_mild

/-- info: 'SvelteSSR.Pkg00Front28.between_mild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.between_mild

/-- info: 'SvelteSSR.Pkg00Front28.shut_mild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.shut_mild

/-- info: 'SvelteSSR.Pkg00Front28.repair_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repair_mild

/-- info: 'SvelteSSR.Pkg00Front28.repairL_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repairL_mild

/-- info: 'SvelteSSR.Pkg00Front28.repairI_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.repairI_mild

/-- info: 'SvelteSSR.Pkg00Front28.root_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.root_mild

/-- info: 'SvelteSSR.Pkg00Front28.mismatch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.mismatch_iff

/-- info: 'SvelteSSR.Pkg00Front28.no_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.no_marker

/-- info: 'SvelteSSR.Pkg00Front28.hydrate_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.hydrate_doc

/-- info: 'SvelteSSR.Pkg00Front28.tree_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.tree_of

/-- info: 'SvelteSSR.Pkg00Front28.server_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.server_run

/-- info: 'SvelteSSR.Pkg00Front28.server_adopted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.server_adopted

/-- info: 'SvelteSSR.Pkg00Front28.render_adopted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.render_adopted

/-- info: 'SvelteSSR.Pkg00Front28.trailing_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.trailing_mismatch

/-- info: 'SvelteSSR.Pkg00Front28.sample_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front28.sample_reads
