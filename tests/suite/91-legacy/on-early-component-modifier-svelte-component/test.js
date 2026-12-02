import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.component-modifier', 'legacy.svelte-component.early.directive'],
	description: 'A modifier other than once on an on: directive of svelte:component is rejected',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_component_modifier' }
});
