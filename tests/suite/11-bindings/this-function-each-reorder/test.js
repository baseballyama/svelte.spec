import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.function', 'bind.this.each'],
	description: 'A function binding for bind:this inside a keyed each block calls the setter for the new index of each moved element (from the Svelte test bind-getter-setter-loop)',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '12345');
		button.click();
		flushSync();
		assert.equal(output.textContent, '51423');
	}
});
