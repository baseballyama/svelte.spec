import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.capture'],
	description: 'A capture listener of an ancestor runs before the listener of the target, and a non-capture listener of the ancestor after it',
	kind: 'runtime',
	compileOptions: { runes: false },
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['div capture', 'button', 'div bubble']);
	}
});
