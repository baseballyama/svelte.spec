import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.test-order'],
	description: 'Tests are evaluated in order and evaluation stops at the first truthy test',
	kind: 'runtime',
	html: '<button>a</button><output>A</output>',

	test({ target, assert, flushSync, logs, mode }) {
		assert.deepEqual(logs, ['a']);
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, 'B');
		assert.deepEqual(logs, ['a', 'a', 'b']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['a']);
	}
});
