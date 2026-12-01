import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.each'],
	description: 'bind:this inside an each block with each-block variables in the expression assigns each element at its own position, and null at that position when the item is destroyed',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'a,b,c');
		button.click();
		flushSync();
		assert.equal(output.textContent, 'a,b,null');
	}
});
