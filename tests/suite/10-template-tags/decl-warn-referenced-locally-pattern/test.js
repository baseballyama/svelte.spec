import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.warn.referenced-locally'],
	description: 'A read in the pattern of a declarator of a declaration tag (a default value, a computed key) causes state_referenced_locally',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally', 'state_referenced_locally']
});
