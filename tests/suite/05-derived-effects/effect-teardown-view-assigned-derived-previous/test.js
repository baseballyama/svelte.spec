import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values"],
	description: "A teardown sees a derived assigned in the same event handler as a write to its dependency with its value from before both writes. Effects only run on the client (ported from runtime-runes/effect-teardown-assigned-derived-computed-previous)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['teardown: s=0 d=0']);
	}
});
