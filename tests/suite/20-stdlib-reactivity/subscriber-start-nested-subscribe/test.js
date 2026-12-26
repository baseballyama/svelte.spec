import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.start'],
	description: "A start function that reads a derived that calls the same subscribe is called again by that nested call, because no subscription is active until the first call has returned (client and hydrate: no effect runs on the server)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, ['start 1', 'start 2', 'effect']);
	}
});
