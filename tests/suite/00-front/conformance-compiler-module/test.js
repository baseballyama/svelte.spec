import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.module'],
	description: 'Runes in a .svelte.js module are compiled with their semantics',
	kind: 'runtime',
	test({ module, assert }) {
		const c = module.counter();
		c.increment();
		assert.equal(c.doubled, 2);
	},
	testServer({ module, assert }) {
		const c = module.counter();
		c.increment();
		assert.equal(c.doubled, 2);
	}
});
