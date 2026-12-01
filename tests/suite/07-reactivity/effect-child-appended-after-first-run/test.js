import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.tree-position'],
	description: 'An effect takes its place among its siblings when its first run completes: an effect created during that run by a derived owned by the same parent comes first in tree order',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['derived effect', 'pre child']);
	}
});
