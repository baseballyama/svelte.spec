import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.element', 'bind.this.destroy'],
	description: 'When the branches of an if block bind their elements to the same variable, switching branches leaves the variable referring to the element of the new branch: the destroyed element does not overwrite it with null (from the Svelte tests binding-this-unset and binding-this-multiple)',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'true');
		for (const expected of ['false', 'true', 'false']) {
			button.click();
			flushSync();
			assert.equal(output.textContent, expected);
			assert.equal(target.querySelector('canvas').dataset.x, expected);
		}
	}
});
