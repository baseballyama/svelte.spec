import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.module-import-conflict'],
	description: 'A top-level var of the instance script cannot have the name of a module-script import',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate_module_import' }
});
