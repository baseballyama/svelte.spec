import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.server', 'key.server.no-evaluation'],
	description: 'Server rendering outputs the content of a key block without evaluating the key expression; the client evaluates it',
	kind: 'runtime',
	html: '<p>content</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['key']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
