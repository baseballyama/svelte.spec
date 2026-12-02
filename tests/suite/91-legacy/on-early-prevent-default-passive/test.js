import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.passive'],
	description: 'preventDefault before passive on svelte:element is rejected',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_modifier_combination' }
});
