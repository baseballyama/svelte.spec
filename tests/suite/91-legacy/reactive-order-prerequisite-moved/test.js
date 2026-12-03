import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.topological', 'legacy.reactive.initial-run', 'legacy.reactive.server'],
	description: 'A statement that is a prerequisite of an earlier statement is moved before it, so two statements with no dependency between them (B and C) do not keep their source order: C, A, B',
	kind: 'runtime',
	html: '<p>1</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['C', ['A', 1], 'B']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['C', ['A', 1], 'B']);
	}
});
