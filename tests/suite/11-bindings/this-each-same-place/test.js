import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.each'],
	description: 'When the variables of an item change but denote the same place, and the program has assigned another value to that place, the place holds the element afterwards',
	kind: 'runtime',
	ssrHtml: '<p>a</p><p>b</p><button>reload</button><output></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const ps = [...target.querySelectorAll('p')];
		assert.equal(output.textContent, 'a b');
		button.click();
		flushSync();
		assert.deepEqual([...target.querySelectorAll('p')], ps);
		assert.equal(output.textContent, 'a b');
	}
});
