import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.order', 'legacy.lifecycle.reactive-before', 'legacy.lifecycle.server'],
	description: 'In development mode, beforeUpdate and afterUpdate run in the same order as in production mode, and not at all on the server',
	kind: 'runtime',
	compileOptions: { dev: true },
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['reactive', 0], ['before', 0], 'mount', ['after', 0]]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs.slice(4), [['reactive', 1], ['before', 1], ['after', 1]]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [['reactive', 0]]);
	}
});
