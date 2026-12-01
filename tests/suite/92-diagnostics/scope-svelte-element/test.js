import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.svelte-element', 'a11y.static-interactions'],
	description: 'svelte:element is checked as a dynamic, static element: no a11y_click_events_have_key_events, but a11y_no_static_element_interactions',
	kind: 'compile-warning',
	warnings: ['a11y_no_static_element_interactions']
});
