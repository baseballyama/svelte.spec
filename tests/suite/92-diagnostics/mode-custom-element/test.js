import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.mode-independent'],
	description: 'The accessibility warnings are reported for a component compiled as a custom element',
	kind: 'compile-warning',
	compileOptions: { customElement: true },
	warnings: ['a11y_click_events_have_key_events', 'a11y_missing_attribute', 'a11y_missing_content', 'a11y_no_static_element_interactions']
});
