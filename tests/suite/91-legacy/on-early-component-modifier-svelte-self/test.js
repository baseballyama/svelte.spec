import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.component-modifier'],
	description: 'More than one modifier on an on: directive of svelte:self is rejected, even if both are once',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_component_modifier' }
});
