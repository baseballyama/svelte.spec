import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.order', 'legacy.on.modifier.self', 'legacy.on.modifier.prevent-default'],
	description: 'When self rejects an event, preventDefault is not called on it; when self accepts it, preventDefault is called before the handler',
	kind: 'runtime',
	compileOptions: { runes: false },
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions'],
	test({ target, assert, logs, window }) {
		target.querySelector('button').dispatchEvent(new window.MouseEvent('click', { bubbles: true, cancelable: true }));
		assert.deepEqual(logs, [false]);
		target.querySelector('div').dispatchEvent(new window.MouseEvent('click', { bubbles: true, cancelable: true }));
		assert.deepEqual(logs, [false, 'handler', true]);
	}
});
