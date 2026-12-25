import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation'],
	description: 'An effect that reads and writes a source runs again although a rendered derived depends on the same source (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, logs }) {
		assert.deepEqual(logs, [0, 1, 2]);
		assert.htmlEqual(target.innerHTML, '<p>2 * 2 = 4</p>');
	}
});
