import { defineTest } from '#harness';

export default defineTest({
	spec: ["debug.server"],
	description: "On the server a debug tag logs its arguments once",
	kind: "ssr",
	html: "<p>1</p>",

	testServer({ assert, logs }) {
		assert.deepEqual(logs, [{ a: 1, b: 'x' }]);
	}
});
