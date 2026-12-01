import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.assign-pattern'],
	description: 'The head of a for-of or for-in statement may be a store subscription: every iteration calls set',
	kind: 'runtime',
	html: '<p>8 k</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [
			['s', 'set', '7'],
			['s', 'set', '8'],
			['t', 'set', '"k"']
		]);
	}
});
