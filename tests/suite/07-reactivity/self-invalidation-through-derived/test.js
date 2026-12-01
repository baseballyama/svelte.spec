import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation'],
	description: 'An effect that writes a source it depends on through a derived runs again only if the derived value at the end of the run differs from the value the run read: a write after the read re-runs it, a write before the read does not',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['A da=2', 'B db=20', 'A da=20']);
	}
});
