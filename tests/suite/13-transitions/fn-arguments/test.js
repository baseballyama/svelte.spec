import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.arguments'],
	description: 'A transition function receives the element, the parameters and an options object with the direction of the directive',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');

		button.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['both true both', 'in true in']);

		logs.length = 0;
		button.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['both true both', 'out true out']);
	}
});
