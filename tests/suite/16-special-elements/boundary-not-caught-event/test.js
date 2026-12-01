import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.not-caught'],
	description: 'An error thrown by an event handler is not handled by the boundary (no server mode: there are no events on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'spec_user_click_error',
	async test({ target, flushSync, logs, assert }) {
		target.querySelector('button').click();
		flushSync();
		await Promise.resolve();
		assert.htmlEqual(target.innerHTML, '<button>x</button>');
		assert.deepEqual(logs, []);
	}
});
