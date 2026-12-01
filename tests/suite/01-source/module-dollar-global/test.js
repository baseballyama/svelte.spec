import { defineTest } from '#harness';

export default defineTest({
spec: ['source.module.dollar-global'],
	description: 'An undeclared $-prefixed name in a Svelte module is a global variable reference',
	kind: 'runtime',

	test({ module, assert }) {
		assert.equal(module.read(), 42);
	}
});
