import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.equality","derived.lazy.recompute"],
	description: "Outside any reaction, after a write to a dependency of an inner derived, reading the outer derived re-evaluates the inner one; the outer one is not re-evaluated because the inner value is unchanged (ported from runtime-runes/derived-unowned-7)",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['computing C', ['computing B', 'a'], 'foo', ['computing B', 'aaa'], 'foo']);
	}
});
