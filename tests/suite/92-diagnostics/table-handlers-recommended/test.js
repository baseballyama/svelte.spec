import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.noninteractive-interactions', 'a11y.click-events'],
	description: 'Each of the six recommended interactive handlers alone on a p element (non-interactive) is reported as a non-interactive element with interactions (the 27 others are in table-handlers-recommended-near-miss)',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events', ...Array(6).fill('a11y_no_noninteractive_element_interactions')]
});
