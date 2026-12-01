import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.value-update', 'each.keyed.reuse'],
	description: 'When an element with an existing key is a different value, the item is reused and its context refers to the new value',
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
