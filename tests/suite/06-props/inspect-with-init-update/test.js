import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.init', 'inspect.with.update', 'inspect.server.with'],
	description: 'The callback runs with "init" when the $inspect statement executes and with "update" synchronously after each change of an inspected value',
	kind: 'runtime',
	compileOptions: { dev: true },

	test({ target, assert, logs }) {
		assert.deepEqual(logs, ['before', ['init', 0, 'a'], 'after']);
		target.querySelector('button').click();
		assert.deepEqual(logs, ['before', ['init', 0, 'a'], 'after', ['update', 1, 'a'], 'between', ['update', 1, 'b']]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['before', ['init', 0, 'a'], 'after']);
	}
});
