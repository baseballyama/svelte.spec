import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.maybe-dirty-check'],
	description: 'A derived that depends only on deriveds is re-evaluated only if one of them got a new version',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['label', 'parity', 'effect even', 'parity']);
	}
});
