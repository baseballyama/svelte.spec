import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.each'],
	description: 'When the index of a keyed each item changes, its element is assigned at the new index (and the old place is taken by the element now there)',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const spans = [...target.querySelectorAll('span')];
		assert.equal(output.textContent, 'a,b,c');
		button.click();
		flushSync();
		assert.equal(output.textContent, 'c,b,a');
		assert.deepEqual(
			[...target.querySelectorAll('span')],
			[spans[2], spans[1], spans[0]]
		);
	}
});
