import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed-determination'],
	description: 'A key that is exactly the index identifier makes the block behave as an unkeyed block (positions keep their nodes)',
	kind: 'runtime',
	html: '<button>reverse</button><output><span>a</span><span>b</span></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const before = [...output.querySelectorAll('span')];
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>b</span><span>a</span>');
		assert.deepEqual([...output.querySelectorAll('span')], before);
	}
});
