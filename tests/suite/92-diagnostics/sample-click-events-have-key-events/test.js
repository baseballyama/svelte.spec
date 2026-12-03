import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.click-events'],
	description: 'A click handler without a key handler on a non-interactive, visible element is reported (ported from validator/a11y-click-events-have-key-events)',
	kind: 'compile-warning',
	warnings: [
		'a11y_click_events_have_key_events',
		'a11y_click_events_have_key_events',
		'a11y_click_events_have_key_events',
		'a11y_click_events_have_key_events',
		'a11y_click_events_have_key_events',
		'a11y_click_events_have_key_events',
		'a11y_click_events_have_key_events',
		'a11y_click_events_have_key_events'
	]
});
