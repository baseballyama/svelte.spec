import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.pre.immediate","effect.nested.rerun"],
	description: "A $effect.pre created while another $effect.pre runs, during initialization or during a later flush, runs synchronously before the call returns (ported from runtime-runes/pre-effect-ordering)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['outer start 0', 'inner 0', 'outer end 0', 'outer start 1', 'inner 1', 'outer end 1']);
	}
});
