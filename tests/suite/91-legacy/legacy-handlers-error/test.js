import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.handlers'],
	description: 'An error thrown by one handler does not prevent the others from running; it is rethrown in a microtask',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'user_error',
	async test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['second']);
		await new Promise((r) => setTimeout(r, 0));
	}
});
