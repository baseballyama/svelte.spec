import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.on.modifiers'],
	description: 'In legacy mode, on: directives on components accept no modifier other than once',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'event_handler_invalid_component_modifier' }
});
