import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.imports"],
	description: "Type-only imports and exports are removed, so the modules they name are not loaded by them",
	kind: 'runtime',
	html: "<p>valueundefined</p>",

	test({ assert, logs }) {
		assert.deepEqual(logs, []);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
