import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.mouse-events.mouseover'],
	description: 'mouseover needs focus or focusin',
	kind: 'compile-warning',
	warnings: ['a11y_mouse_events_have_key_events']
});
