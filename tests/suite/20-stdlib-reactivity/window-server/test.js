import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.window.server"],
	description: "In the server variant every current is undefined",
	kind: "runtime",

	test({ module: m, assert }) {
		assert.equal(typeof m.w.innerWidth.current, 'number');
	},

	testServer({ module: m, assert }) {
		for (const [name, v] of Object.entries(m.w)) assert.equal(v.current, undefined, name);
	}
});
