import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'Near misses of CheckBindingReactivity step 3: a member of an each item of a plain (non-store) array, and a member of a prop that the parent passes from a store subscription without binding it, are not exempt and warn',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, runes: true },
	runtimeWarnings: ['binding_property_non_reactive', 'binding_property_non_reactive'],

	test({ target, assert }) {
		const each = target.querySelector('input.each');
		const prop = target.querySelector('input.prop');
		assert.equal(each.value, 'a');
		assert.equal(prop.value, 'b');
	}
});
