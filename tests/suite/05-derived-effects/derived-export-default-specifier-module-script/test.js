import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.export'],
	description: 'export { d as default } of a derived in the module script of a component is rejected with derived_invalid_export',
	kind: 'compile-error',
	error: { code: 'derived_invalid_export' }
});
