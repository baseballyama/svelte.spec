import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.server.flushsync', 'reactivity.server.untrack', 'reactivity.server.tick', 'reactivity.server.settled', 'reactivity.server.abort-signal'],
	description: 'During server rendering, flushSync() returns undefined, untrack(fn) returns fn(), tick() and settled() return promises resolving to undefined, getAbortSignal() returns the non-aborted signal of the rendering, and outside a rendering it returns a new non-aborted signal (server mode only: these are the server build of the functions)',
	kind: 'runtime',
	modes: ['server'],
	html: '<p>undefined 42 true true true false</p>',
	async testServer({ assert, logs }) {
		await new Promise((r) => setTimeout(r, 10));
		assert.deepEqual(logs, ['tick undefined', 'settled undefined', 'outside true false true']);
	}
});
