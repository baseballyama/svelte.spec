import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.forward-component'],
	description: 'An on: directive without a value on a component forwards that component\'s events to the listeners of the enclosing component',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [42]);
	}
});
