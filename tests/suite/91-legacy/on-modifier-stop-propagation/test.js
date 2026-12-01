import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.stop-propagation'],
	description: 'The stopPropagation modifier stops the event from reaching ancestors',
	kind: 'runtime',
	compileOptions: { runes: false },
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['inner']);
	}
});
