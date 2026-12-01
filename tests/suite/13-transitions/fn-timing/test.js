import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.timing'],
	description: 'Transition functions are called during the flush that adds or removes the element, while it is in the document',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		assert.deepEqual(logs, []);
		flushSync();
		assert.deepEqual(logs, ['in true']);

		button.click();
		assert.deepEqual(logs, ['in true']);
		flushSync();
		assert.deepEqual(logs, ['in true', 'out true']);
	}
});
