import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.batching","effect.teardown.values"],
	description: "Two writes before a flush re-run the effect once with the last value; its teardown sees the value of the previous run, not the intermediate one (ported from runtime-runes/effect-teardown-multiple-writes)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['register: one', 'unregister: one', 'leftover: none', 'register: three']);
	}
});
