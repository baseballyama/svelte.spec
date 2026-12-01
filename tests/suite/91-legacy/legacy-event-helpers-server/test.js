import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.server-stubs'],
	description: 'On the server, the event helpers of svelte/legacy do nothing and return undefined, even outside a component (server only: the client behavior is covered by other tests)',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert }) {
		assert.deepEqual(module.call_all(), Array(10).fill(undefined));
	}
});
