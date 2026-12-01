import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.handlers', 'a11y.click-events'],
	description: 'Legacy on: directives contribute handler names',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events']
});
