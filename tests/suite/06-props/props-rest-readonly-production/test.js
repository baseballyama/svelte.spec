import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.readonly'],
	description: 'In production mode, assigning a property of the rest props object throws a TypeError and does not change it (no server mode: server rendering does not create a read-only object)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p></p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [true]);
	}
});
