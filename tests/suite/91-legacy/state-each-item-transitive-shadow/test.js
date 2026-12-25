import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-transitive'],
	description: 'A context name that shadows an outer name does not stop the collection from being followed to the dependencies of its statement',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [1, 2]);
	}
});
