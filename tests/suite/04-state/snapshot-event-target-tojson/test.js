import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.snapshot.tojson', 'state.snapshot.event-target'],
	description: 'An EventTarget that has a callable toJSON property is replaced by the snapshot of its result, like any other object',
	kind: 'runtime',
	compileOptions: { dev: true },
	modes: ['client', 'hydrate'],

	test({ target, assert }) {
		assert.htmlEqual(target.innerHTML, '<p>false json</p>');
	}
});
