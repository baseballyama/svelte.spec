import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation.nested'],
	description: 'A write made by a child effect that runs synchronously inside its parent counts as a write of the parent run: the parent, which read the source, runs again',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>1</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['P 0', 'P 1']);
	}
});
