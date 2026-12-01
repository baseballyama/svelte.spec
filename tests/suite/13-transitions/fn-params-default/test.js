import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.params-default'],
	description: 'Without parameters, or with undefined or null parameters, a transition function receives a new empty object',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['none {} true', 'null {} true', 'undefined {} true', 'zero 0 false']);
	}
});
