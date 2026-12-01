import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.server.key'],
	description: 'Server rendering does not evaluate the key expression',
	kind: 'ssr',
	html: '<span>a</span><span>b</span>',

	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
