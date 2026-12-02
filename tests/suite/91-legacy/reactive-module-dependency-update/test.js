import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.module-dependency'],
	description: 'Each reference in a reactive statement to a module-script binding reassigned by an update expression is warned about',
	kind: 'compile-warning',
	warnings: ['reactive_declaration_module_script_dependency', 'reactive_declaration_module_script_dependency']
});
