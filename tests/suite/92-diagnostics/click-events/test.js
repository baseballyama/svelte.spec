import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.click-events'],
	description: 'A click handler on a non-interactive element needs a key handler',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events']
});
