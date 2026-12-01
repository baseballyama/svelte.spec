import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.no-context'],
	description: 'Without an as clause the body is rendered once per element, with the index if declared',
	kind: 'runtime',
	html: '<button>more</button><output><i>0</i><i>1</i>|<b>x</b><b>x</b></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, '<i>0</i><i>1</i><i>2</i>|<b>x</b><b>x</b>');
	}
});
