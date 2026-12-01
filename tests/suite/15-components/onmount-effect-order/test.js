import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.onmount.effect'],
	description: 'onMount callbacks and top-level $effect functions of a component run in the order in which they were registered',
	kind: 'runtime',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['effect 1', 'mount 1', 'effect 2', 'mount 2']);
	}
});
