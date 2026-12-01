import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.passive'],
	description: 'passive together with preventDefault is rejected, in either order',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_modifier_combination' }
});
