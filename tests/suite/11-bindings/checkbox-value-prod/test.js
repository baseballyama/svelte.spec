import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.checkbox'],
	description: 'The bind_invalid_checkbox_value error is a development mode check: in production mode bind:value on an input whose type becomes checkbox does not throw',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: false },

	test({ target, assert, flushSync }) {
		const [checkbox, x] = target.querySelectorAll('button');
		checkbox.click();
		flushSync();
		x.click();
		flushSync();
		assert.equal(target.querySelector('input').type, 'checkbox');
	}
});
