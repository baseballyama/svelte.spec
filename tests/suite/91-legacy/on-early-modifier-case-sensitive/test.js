import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.modifier'],
	description: 'Modifier names are case-sensitive: preventdefault is not a valid modifier',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_modifier' }
});
