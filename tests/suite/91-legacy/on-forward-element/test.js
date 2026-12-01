import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.forward'],
	description: 'An on: directive without a value on an element forwards the event to the listeners of the component',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['parent', 'click', 'BUTTON']]);
	}
});
