import { defineTest } from '#harness';

export default defineTest({
spec: ['source.module.labeled-dollar'],
	description: 'A $: statement in a Svelte module is an ordinary labeled statement, evaluated once',
	kind: 'runtime',

	test({ module, assert }) {
		assert.equal(module.get(), 2);
	},

	testServer({ module, assert }) {
		assert.equal(module.get(), 2);
	}
});
