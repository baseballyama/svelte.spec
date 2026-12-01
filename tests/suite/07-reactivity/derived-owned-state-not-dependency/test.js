import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.owned.derived', 'reactivity.set.unsafe-mutation.owned'],
	description: 'State created while a derived runs can be written by it and is not a dependency of that derived',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [owned, n] = target.querySelectorAll('button');
		owned.click();
		flushSync();
		assert.deepEqual(logs, ['evaluate 11', 'effect 11']);
		n.click();
		flushSync();
		assert.deepEqual(logs, ['evaluate 11', 'effect 11', 'evaluate 21', 'effect 21']);
	}
});
