import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.order-update'],
	description:
		'The user effects of a new each item run before those of the kept items, unless a kept item gets a new value that its text reads: the batch then traverses the tree again and all of them run in tree order',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [keep, change] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['0: 0']);

		logs.length = 0;
		keep.click();
		flushSync();
		assert.deepEqual(logs, ['1: 1', '0: 1']);

		logs.length = 0;
		change.click();
		flushSync();
		assert.deepEqual(logs, ['0: 2', '1: 2', '2: 2']);
	}
});
