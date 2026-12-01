import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.topological', 'legacy.reactive.implicit-declaration', 'legacy.reactive.rerun'],
	description: 'A statement that assigns a variable runs before the statements that depend on it',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['1 + 2 = 3']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['1 + 2 = 3', '2 + 2 = 4']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['1 + 2 = 3']);
	}
});
