import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.onmount.cleanup'],
	description: 'An async onMount callback returns a promise, which is not a cleanup function: nothing is called when the component is destroyed',
	kind: 'runtime',
	html: '<button>hide</button><p>child</p>',

	async test({ target, assert, flushSync, logs }) {
		await Promise.resolve();
		target.querySelector('button').click();
		flushSync();
		await Promise.resolve();
		assert.deepEqual(logs, ['mount']);
	}
});
