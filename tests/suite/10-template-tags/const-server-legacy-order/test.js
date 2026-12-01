import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.server", "const.legacy-order"],
	description: "On the server in legacy mode, const tags are evaluated in dependency order",
	kind: "ssr",
	compileOptions: {"runes":false},
	html: "<p>ab</p>",

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['b', 'ab']);
	}
});
