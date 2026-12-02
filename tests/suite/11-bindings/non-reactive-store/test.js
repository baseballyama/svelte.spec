import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'No non-reactive warning for a member of a store subscription, even though the store holds a plain object (dev only)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, runes: true },
	runtimeWarnings: [],

	test({ target, assert }) {
		const [input] = target.querySelectorAll('input');
		assert.equal(input.value, 'a');
	}
});
