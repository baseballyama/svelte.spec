import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'reactivity.set.self-invalidation.nested'],
	description: "An effect that read a source runs again if a derived that it evaluates later in the same run writes the source in untrack (client and hydrate: no effect runs on the server)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, [0, 1]);
	}
});
