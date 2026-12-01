import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.handlers'],
	description: 'A quoted single-expression event attribute is an event attribute',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions']
});
