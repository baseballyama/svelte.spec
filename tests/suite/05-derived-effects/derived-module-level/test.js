import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.module"],
	description: "A derived declared in a .svelte.js module is reactive and lazily evaluated, on the client and on the server",
	kind: 'runtime',
	test({ module, assert }) {
		assert.equal(module.count(), 0);
		assert.equal(module.get(), 2);
		module.inc();
		assert.equal(module.get(), 4);
	},
	testServer({ module, assert }) {
		assert.equal(module.count(), 0);
		assert.equal(module.get(), 2);
		module.inc();
		assert.equal(module.get(), 4);
	}
});
