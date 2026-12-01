import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.equality'],
	description: 'Keys are compared with SameValueZero: NaN matches NaN and -0 matches +0, so the items are reused',
	kind: 'runtime',
	html: '<button>replace</button><output><span>a</span><span>b</span></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const [a, b] = output.querySelectorAll('span');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>B</span><span>A</span>');
		assert.deepEqual([...output.querySelectorAll('span')], [b, a]);
	}
});
