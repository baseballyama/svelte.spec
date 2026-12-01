import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.on.modifiers'],
	description: 'on: directives on components accept no modifier other than once',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_component_modifier' }
});
