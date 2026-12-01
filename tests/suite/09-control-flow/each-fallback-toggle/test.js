import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.fallback'],
	description: 'The else clause is rendered exactly when the list is empty, and removed when it becomes non-empty',
	kind: 'runtime',
	html: '<button>add</button><button>clear</button><output><b>empty</b></output>',

	test({ target, assert, flushSync }) {
		const [add, clear] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		add.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>0</i>');
		add.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>0</i><i>1</i>');
		clear.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<b>empty</b>');
	}
});
