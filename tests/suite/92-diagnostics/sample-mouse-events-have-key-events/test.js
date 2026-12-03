import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.mouse-events.mouseover', 'a11y.mouse-events.mouseout'],
	description: 'mouseover without focus and mouseout without blur are reported (ported from validator/a11y-mouse-events-have-key-events)',
	kind: 'compile-warning',
	warnings: ['a11y_mouse_events_have_key_events', 'a11y_mouse_events_have_key_events']
});
