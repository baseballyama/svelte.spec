import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.order'],
	description: 'Modifiers apply in a fixed order regardless of source order: when self rejects the event, preventDefault is not called',
	kind: 'runtime',
	compileOptions: { runes: false },
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions'],
	test({ target, assert, logs }) {
		target.querySelector('button').dispatchEvent(new window.MouseEvent('click', { bubbles: true, cancelable: true }));
		assert.deepEqual(logs, [false]);
		target.querySelector('div').dispatchEvent(new window.MouseEvent('click', { bubbles: true, cancelable: true }));
		assert.deepEqual(logs, [false, 'handler', true]);
	}
});
