import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.nested.rerun","effect.teardown.rerun","effect.timing.mount"],
	description: "An effect created by a function called from the condition of an {#if} block runs after mount, and is destroyed (its teardown called) when the condition is re-evaluated (ported from runtime-runes/clean-block-inner-effects)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, [['effect', 1]]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['effect', 1], ['clean', 1], ['effect', 2]]);
	}
});
