import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.on.modifiers'],
	description: 'on: directives on components accept only the once modifier, and no other one besides it',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_component_modifier' }
});
