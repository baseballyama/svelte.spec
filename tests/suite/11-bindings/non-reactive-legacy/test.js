import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'No non-reactive warning in legacy mode (dev only)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, runes: false },
	runtimeWarnings: [],

	test({ target, assert }) {
		const [input] = target.querySelectorAll('input');
		assert.equal(input.value, 'a');
	}
});
