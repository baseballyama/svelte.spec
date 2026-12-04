import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.fallback'],
	description: 'An each block whose else clause is empty shows the items when the list becomes non-empty',
	kind: 'runtime',
	html: '<button>add</button><output></output>',

	test({ target, assert, flushSync }) {
		const [add] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		add.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>a</p>');
	}
});
