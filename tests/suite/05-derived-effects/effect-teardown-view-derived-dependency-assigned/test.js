import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write","derived.override.reset"],
	description: "A teardown that assigns a derived on which an assigned derived depends then reads the outer derived re-evaluated from the assigned value. Effects only run on the client (ported from runtime-runes/effect-teardown-assigned-derived-dependency-assigned)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['before dependency assignment: 10', 'after dependency assignment: 14']);
	}
});
