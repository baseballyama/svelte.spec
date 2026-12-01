import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.checkbox'],
	description: 'In development mode, bind:value throws bind_invalid_checkbox_value when the input type becomes checkbox and the value is next synchronized',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'bind_invalid_checkbox_value',

	test({ target, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		input.dispatchEvent(new window.Event('input'));
	}
});
