import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.deps.dynamic","derived.memo","derived.read.current"],
	description: "A derived created and read in an event handler, outside any reaction, is re-evaluated only after a write to a value its last evaluation read: a write to a value read only by a branch not taken, or no longer read, does not re-evaluate it (ported from runtime-runes/derived-unowned-6)",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['computing', 'a', 'a', 'computing', 'bb', 'bb']);
	}
});
