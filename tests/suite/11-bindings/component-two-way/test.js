import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.get', 'bind.component.set'],
	description: 'bind:prop on a component passes a prop whose reads evaluate the binding expression and whose writes assign it',
	kind: 'runtime',
	ssrHtml: '<button>hi</button><input value="hi" /><output>hi</output>',

	test({ target, assert, flushSync, mode }) {
		// when a hydrated control loses its server-rendered value/checked/text default is implementation-defined (Annex E)
		if (mode === 'client') assert.htmlEqual(target.innerHTML, '<button>hi</button><input /><output>hi</output>');
		const [button] = target.querySelectorAll('button');
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, 'hi');
		button.click();
		flushSync();
		assert.equal(output.textContent, 'hi!');
		assert.equal(input.value, 'hi!');

		input.value = 'x';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(button.textContent, 'x');
	}
});
