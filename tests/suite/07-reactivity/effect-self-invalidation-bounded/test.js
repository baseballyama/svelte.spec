import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'reactivity.inv.no-lost-updates', 'reactivity.inv.termination'],
	description: 'An effect that changes a source it depends on is scheduled again and re-runs until it stops changing it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>3</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['run 1', 'run 2', 'run 3', 'run 3']);
	}
});
