import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.each'],
	description: 'When an item moves to another index, its element is assigned at the new index, and null is assigned at the old index if that place still refers to the element',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '0:a,1:b');
		button.click();
		flushSync();
		assert.equal(output.textContent, '0:b,1:null');
	}
});
