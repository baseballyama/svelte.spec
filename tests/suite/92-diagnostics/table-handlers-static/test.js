import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.static-interactions', 'a11y.click-events', 'a11y.mouse-events.mouseover', 'a11y.mouse-events.mouseout'],
	description: 'Each of the 33 interactive handlers alone on a div is reported as a static element interaction',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events', ...Array(2).fill('a11y_mouse_events_have_key_events'), ...Array(33).fill('a11y_no_static_element_interactions')]
});
