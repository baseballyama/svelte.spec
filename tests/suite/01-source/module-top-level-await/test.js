import { defineTest } from '#harness';

export default defineTest({
spec: ['source.module.top-level-await'],
	description: 'A Svelte module may use top-level await without experimental.async',
	kind: 'runtime',

	test({ module, assert }) {
		assert.equal(module.answer.value, 42);
	},

	testServer({ module, assert }) {
		assert.equal(module.answer.value, 42);
	}
});
