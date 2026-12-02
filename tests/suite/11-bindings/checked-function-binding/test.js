import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.function', 'bind.checked.initial', 'bind.checked.change-event'],
	description: 'A function binding for bind:checked calls the setter with the checked property after change and writes the truthiness of the getter value (from the Svelte test bind-getter-setter)',
	kind: 'runtime',
	ssrHtml: '<input type="checkbox" checked /><button>on</button><output>true</output>',

	test({ target, assert, flushSync, logs }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.checked, true);
		input.click();
		flushSync();
		assert.deepEqual(logs, [['set', false]]);
		assert.equal(output.textContent, 'false');
		button.click();
		flushSync();
		assert.equal(input.checked, true);
		assert.deepEqual(logs, [['set', false]]);
	}
});
