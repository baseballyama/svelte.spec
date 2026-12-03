import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependency-order', 'legacy.reactive.topological'],
	description: 'The dependencies of a statement are ordered by their first reference, excluded or not (x in obj[x] = 1 comes before y), so the statement that assigns x runs before the one that assigns y, although it comes later in the source',
	kind: 'runtime',
	html: '<p>1 2</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['X', 'Y', ['R', 2, 1]]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['X', 'Y', ['R', 2, 1]]);
	}
});
