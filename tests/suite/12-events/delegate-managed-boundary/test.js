import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.managed-boundary'],
	description: 'A managed listener added with on() to an ancestor runs after the delegated handlers of its descendants and before those of its own ancestors',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['button onclick', 'on section', 'div onclick']);
	}
});
