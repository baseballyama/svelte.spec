import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.server"],
	description: "On the server the initializers of const tags are evaluated once each, in source order (runes mode)",
	kind: "ssr",
	html: "<p>aba</p>",

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['a', 'b']);
	}
});
