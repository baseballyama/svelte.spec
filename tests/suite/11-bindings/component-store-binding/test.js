import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.store'],
	description: 'Binding to a store subscription $store writes the store with set',
	kind: 'runtime',
	compileOptions: { runes: true },
	ssrHtml: '<button>1</button><input type="number" value="1" /><output>1</output>',

	test({ target, assert, flushSync, mode }) {
		// when a hydrated control loses its server-rendered value/checked/text default is implementation-defined (Annex E)
		if (mode === 'client') assert.htmlEqual(target.innerHTML, '<button>1</button><input type="number" /><output>1</output>');
		const [button] = target.querySelectorAll('button');
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, '1');
		button.click();
		flushSync();
		assert.equal(output.textContent, '2');
		input.value = '7';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(button.textContent, '7');
	}
});
