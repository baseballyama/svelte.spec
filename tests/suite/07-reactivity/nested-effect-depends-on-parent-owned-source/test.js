import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.owned.nested-effect'],
	description: 'A source created by the run of a parent effect is an ordinary dependency of a child effect that reads it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['A', 'A1 box 0', 'A1 box 1']);
	}
});
