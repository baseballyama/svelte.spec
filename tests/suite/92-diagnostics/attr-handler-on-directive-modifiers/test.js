import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.handlers', 'a11y.click-events'],
	description: 'An on: directive with modifiers contributes its event name without the modifiers: on:click|once is a click handler',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions']
});
