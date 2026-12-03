import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.export'],
	description: 'export { d as default } of a derived in the instance script of a component is rejected with module_illegal_default_export',
	kind: 'compile-error',
	error: { code: 'module_illegal_default_export' }
});
