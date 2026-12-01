import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.component-modifier'],
	description: 'A modifier other than once on a component event listener is rejected',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_component_modifier' }
});
