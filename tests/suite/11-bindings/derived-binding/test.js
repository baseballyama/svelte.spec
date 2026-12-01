import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.accessors.derived'],
	description: 'Binding a derived declared with let: the binding assigns the derived, overriding it until a dependency changes, and the input then shows the re-evaluated value',
	kind: 'runtime',
	ssrHtml: '<input type="number" value="2" /><button>inc</button><output>1 2</output>',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, '2');
		input.value = '42';
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, '1 42');
		button.click();
		flushSync();
		assert.equal(output.textContent, '2 4');
		assert.equal(input.value, '4');
	}
});
