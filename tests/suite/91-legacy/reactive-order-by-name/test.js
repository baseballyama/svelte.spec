import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.topological'],
	description: 'Statements are ordered by binding name: a statement that assigns a local x in a nested function runs before a statement that depends on the top-level x',
	kind: 'runtime',
	html: '',
	test({ assert, logs }) {
		assert.deepEqual(logs, [['r1', 5], ['r2', 1]]);
	}
});
