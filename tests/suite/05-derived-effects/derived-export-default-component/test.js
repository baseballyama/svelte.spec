import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.export'],
	description: 'In a component, an export default declaration of a derived binding is rejected with module_illegal_default_export, not derived_invalid_export',
	kind: 'compile-error',
	error: { code: 'module_illegal_default_export' }
});
