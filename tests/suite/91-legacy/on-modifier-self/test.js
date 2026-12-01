import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.self'],
	description: 'The self modifier calls the handler only when the event target is the element itself',
	kind: 'runtime',
	compileOptions: { runes: false },
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, []);
		target.querySelector('div').click();
		assert.deepEqual(logs, [['self', 'DIV']]);
	}
});
