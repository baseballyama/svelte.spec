import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.destroy'],
	description: 'When the element is destroyed, bind:this assigns null; when it is created again, the new element is assigned',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'P');
		button.click();
		flushSync();
		assert.equal(output.textContent, 'null');
		button.click();
		flushSync();
		assert.equal(output.textContent, 'P');
		assert.equal(target.querySelector('p') !== null, true);
	}
});
