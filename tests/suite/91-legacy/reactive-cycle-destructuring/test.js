import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.cycle'],
	description: 'A cycle formed by destructuring assignments of reactive statements is rejected',
	kind: 'compile-error',
	error: { code: 'reactive_declaration_cycle' }
});
