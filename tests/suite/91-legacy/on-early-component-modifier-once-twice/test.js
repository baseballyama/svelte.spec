import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.component-modifier'],
	description: 'More than one modifier on a component event listener is rejected, even when each is once',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_component_modifier' }
});
