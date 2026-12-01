import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.server.memo","derived.memo"],
	description: "During server rendering a derived whose dependencies did not change is evaluated at most once",
	kind: 'runtime',
	html: '<p>4 4</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['compute']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['compute']);
	}
});
