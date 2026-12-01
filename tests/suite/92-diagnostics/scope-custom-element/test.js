import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.elements'],
	description: 'Custom elements are checked (they are static elements)',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions']
});
