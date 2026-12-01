import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.creation-warning'],
	description: 'legacy_component_creation is also emitted for an expression statement in a module compiled with compileModule',
	kind: 'compile-warning',
	warnings: ['legacy_component_creation']
});
