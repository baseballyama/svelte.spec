import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.handlers', 'a11y.click-events', 'a11y.static-interactions'],
	description: 'A legacy forwarding on:click directive contributes the handler name click',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions']
});
