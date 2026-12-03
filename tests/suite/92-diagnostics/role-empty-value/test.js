import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.effective', 'a11y.click-events', 'a11y.static-interactions'],
	description: 'An empty role value is a non-null effective role that is not an ARIA role: click and static interaction rules apply as for an unknown role',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions']
});
