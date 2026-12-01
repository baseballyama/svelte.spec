import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.module-dependency'],
	description: 'A reactive statement that reads a reassigned module-script variable is warned about',
	kind: 'compile-warning',
	warnings: ['reactive_declaration_module_script_dependency']
});
