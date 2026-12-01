import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.element'],
	description: 'bind:this may target a variable that is not state; the variable is assigned the element',
	kind: 'runtime',
	compileOptions: { runes: true },

	test({ target, assert, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		assert.deepEqual(logs, ['DIV']);
	}
});
