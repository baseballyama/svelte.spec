import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.slot-no-deprecation'],
	description: 'Near miss: the same slot element in a runes-mode component that is not a custom element component causes slot_element_deprecated',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['slot_element_deprecated']
});
