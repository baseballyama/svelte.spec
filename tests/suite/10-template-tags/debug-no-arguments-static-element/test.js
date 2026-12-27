import { defineTest } from '#harness';

export default defineTest({
	spec: ['debug.log', 'debug.server'],
	description: 'A debug tag without arguments in an element whose other children are static logs once, like one at the top level',
	kind: 'runtime',
	html: '<p>text</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [{}]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, [{}]);
	}
});
