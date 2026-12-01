import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.server.flushsync', 'reactivity.server.untrack', 'reactivity.server.tick', 'reactivity.server.settled', 'reactivity.server.abort-signal'],
	description: 'On the server, flushSync() returns undefined, untrack(fn) returns fn(), tick() and settled() return promises resolving to undefined, and getAbortSignal() returns a non-aborted signal even outside a reaction',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		assert.deepEqual(await module.run(), [
			'flushSync undefined',
			'untrack 42',
			'tick promise true undefined',
			'settled promise true undefined',
			'signal true false'
		]);
	}
});
