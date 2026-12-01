import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.passive'],
	description: 'The passive modifier adds a passive listener, so preventDefault has no effect inside it',
	kind: 'runtime',
	compileOptions: { runes: false },
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions'],
	test({ target, assert, logs }) {
		target.querySelector('button').dispatchEvent(new window.MouseEvent('click', { bubbles: true, cancelable: true }));
		assert.deepEqual(logs, [false]);
	}
});
