import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.noninteractive-interactions', 'a11y.mouse-events.mouseover', 'a11y.mouse-events.mouseout'],
	description: "The 27 interactive handlers that are not recommended do not make a p element a non-interactive element with interactions (only a11y_mouse_events_have_key_events is reported for mouseover and mouseout)",
	kind: 'compile-warning',
	warnings: [...Array(2).fill('a11y_mouse_events_have_key_events')]
});
