import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.write","effect.teardown.values"],
	description: "A teardown that writes the same values that the event handler wrote before the flush (a source and an assigned derived) reads the written values afterwards. Effects only run on the client (ported from runtime-runes/effect-teardown-write-same-value)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['before: 0 10', 'after: 1 20']);
	}
});
