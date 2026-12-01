import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.update'],
	description: 'A binding to a variable that is not state assigns the variable, but reads of it in the template are not updated',
	kind: 'runtime',
	compileOptions: { runes: true },
	warnings: ['non_reactive_update'],

	test({ target, assert, flushSync, logs }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		input.value = 'b';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		button.click();
		assert.deepEqual(logs, ['b']);
		assert.equal(target.querySelector('p').textContent, 'a');
	}
});
