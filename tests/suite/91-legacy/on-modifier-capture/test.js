import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.capture'],
	description: 'The capture modifier adds the listener for the capture phase',
	kind: 'runtime',
	compileOptions: { runes: false },
	warnings: ['a11y_click_events_have_key_events', 'a11y_no_static_element_interactions'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['outer capture', 'inner', 'outer bubble']);
	}
});
