import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.legacy-order", "const.server"],
	description: "In legacy mode, the const tags referenced by an initializer are evaluated in the order of their first reference in that initializer (b before c), not in their source order",
	kind: "ssr",
	compileOptions: {"runes":false},
	html: "<p>3</p>",

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['b', 'c', 'a']);
	}
});
