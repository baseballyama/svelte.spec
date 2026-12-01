import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.fallback', 'each.remove-transition'],
	description: 'When the list becomes non-empty, the else fragment stays in the DOM until its outro has finished',
	kind: 'runtime',
	html: '<button>add</button><output><i>empty</i></output>',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const empty = output.querySelector('i');

		button.click();
		flushSync();
		raf.tick(50);
		assert.equal(empty.isConnected, true);
		assert.equal(output.querySelectorAll('p').length, 1);
		raf.tick(150);
		assert.equal(empty.isConnected, false);
		assert.htmlEqual(output.innerHTML, '<p>a</p>');
	}
});
