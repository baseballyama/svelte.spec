import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.update', 'reactivity.inv.no-lost-updates'],
	description: "An effect that called subscribe runs again if a derived that it evaluates later in the same run calls update in untrack (client and hydrate: no effect runs on the server)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, [0, 1]);
	}
});
