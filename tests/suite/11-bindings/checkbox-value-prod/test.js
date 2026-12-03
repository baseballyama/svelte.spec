import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.checkbox'],
	description: 'The bind_invalid_checkbox_value error is a development mode check: in production mode bind:value on an input whose type becomes checkbox does not throw, neither when the binding effect runs nor on an input event',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: false },

	test({ target, assert, flushSync }) {
		const [checkbox, x] = target.querySelectorAll('button');
		const output = () => target.querySelector('output');
		checkbox.click();
		flushSync();
		x.click();
		flushSync();
		const input = target.querySelector('input');
		assert.equal(input.type, 'checkbox');
		// the other development-only throw site: an input event on the checkbox
		input.value = 'y';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output().textContent, 'y');
	}
});
