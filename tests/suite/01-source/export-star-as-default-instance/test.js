import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.export.star-as-default'],
	description: "export * as default from '...' in the instance script is rejected",
	kind: 'compile-error',
	error: { code: 'module_illegal_default_export' }
});
