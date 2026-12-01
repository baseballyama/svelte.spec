import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.mouse-events.mouseout'],
	description: 'mouseout needs blur or focusout',
	kind: 'compile-warning',
	warnings: ['a11y_mouse_events_have_key_events']
});
