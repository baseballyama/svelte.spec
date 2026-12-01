import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.click-events', 'a11y.static-interactions'],
	description: 'An unknown or abstract role does not suppress the warning',
	kind: 'compile-warning',
	warnings: ['a11y_unknown_role', 'a11y_click_events_have_key_events', 'a11y_no_static_element_interactions', 'a11y_no_abstract_role', 'a11y_click_events_have_key_events']
});
