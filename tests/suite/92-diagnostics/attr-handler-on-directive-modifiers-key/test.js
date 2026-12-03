import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.handlers', 'a11y.click-events', 'a11y.mouse-events.mouseover'],
	description: 'Key and focus handlers given as on: directives with modifiers count too: on:keydown|preventDefault suppresses a11y_click_events_have_key_events and on:focus|capture suppresses a11y_mouse_events_have_key_events',
	kind: 'compile-warning',
	warnings: ['a11y_no_static_element_interactions', 'a11y_no_static_element_interactions']
});
