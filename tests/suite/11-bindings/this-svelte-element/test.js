import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.element'],
	description: 'bind:this on svelte:element assigns the current element, and the new element when the tag changes',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'DIV');
		button.click();
		flushSync();
		assert.equal(output.textContent, 'SPAN');
	}
});
