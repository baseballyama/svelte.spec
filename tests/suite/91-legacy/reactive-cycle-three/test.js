import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.cycle'],
	description: 'A cycle through three reactive statements is rejected',
	kind: 'compile-error',
	error: { code: 'reactive_declaration_cycle' }
});
