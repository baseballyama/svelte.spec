import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-supports-focus', 'a11y.mouse-events.mouseover', 'a11y.mouse-events.mouseout'],
	description: 'Static elements with an interactive role and an interactive handler must be focusable (ported from validator/a11y-interactive-supports-focus)',
	kind: 'compile-warning',
	warnings: [
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_interactive_supports_focus',
		'a11y_mouse_events_have_key_events',
		'a11y_mouse_events_have_key_events'
	]
});
