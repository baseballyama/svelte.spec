import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.onmount.cleanup', 'lifecycle.onmount.order'],
	description: 'The cleanup returned by an onMount callback reads the current state of the instance when it runs; a parent onMount that recreates the child (with a key block) runs after the child onMount, so the first child is destroyed after its state was set (ported from runtime-runes/onmount-prop-access)',
	kind: 'runtime',

	test({ assert, logs }) {
		assert.deepEqual(logs, [1]);
	}
});
