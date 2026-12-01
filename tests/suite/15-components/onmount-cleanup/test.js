import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.onmount.cleanup'],
	description: 'A function returned by an onMount callback is called when the component is destroyed; another return value is ignored',
	kind: 'runtime',
	html: '<button>hide</button><p>child</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['mount', 'cleanup']);
	}
});
