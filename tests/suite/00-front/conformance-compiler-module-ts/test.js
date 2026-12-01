import { defineTest } from '#harness';

export default defineTest({
	spec: ["conformance.compiler.module"],
	description: "Runes in a .svelte.ts module with erasable type annotations are compiled with their semantics",
	kind: "runtime",
	test: function ({ module, assert }) {
		const c = module.counter();
		c.increment();
		assert.equal(c.doubled, 2);
	},
	testServer: function ({ module, assert }) {
		const c = module.counter();
		c.increment();
		assert.equal(c.doubled, 2);
	}
});
