import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.creation-warning'],
	description: 'An expression statement new C({ target }) where C is the default import of a .svelte file is warned about with legacy_component_creation; a new expression that is not an expression statement is not',
	kind: 'compile-warning',
	warnings: ['legacy_component_creation', 'legacy_component_creation']
});
