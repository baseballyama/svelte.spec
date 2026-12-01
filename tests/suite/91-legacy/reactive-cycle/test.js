import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.cycle'],
	description: 'Reactive statements whose assignments depend on each other are rejected',
	kind: 'compile-error',
	error: { code: 'reactive_declaration_cycle' }
});
