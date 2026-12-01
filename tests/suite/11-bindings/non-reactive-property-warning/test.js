import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'In development mode on the client, binding to a property whose read is not reactive emits binding_property_non_reactive once',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['binding_property_non_reactive'],

	test({ target, assert }) {
		const [a] = target.querySelectorAll('input');
		assert.equal(a.value, 'a');
	}
});
