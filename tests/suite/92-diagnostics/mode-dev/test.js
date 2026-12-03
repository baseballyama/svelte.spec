import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.mode-independent'],
	description: 'The accessibility warnings are reported in development mode',
	kind: 'compile-warning',
	compileOptions: { dev: true },
	warnings: ['a11y_click_events_have_key_events', 'a11y_missing_attribute', 'a11y_missing_content', 'a11y_no_static_element_interactions']
});
