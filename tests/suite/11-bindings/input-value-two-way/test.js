import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.initial', 'bind.value.input-event', 'bind.syntax.shorthand', 'bind.runtime.update', 'bind.value.property', 'bind.server.value'],
	description: 'bind:value sets the input value from state and writes the input value back on input events',
	kind: 'runtime',
	ssrHtml: '<input value="hello" /><button>reset</button><output>hello</output>',

	async test({ target, assert, flushSync, tick, mode }) {
		await tick();
		// when a hydrated input loses its server-rendered value attribute is implementation-defined (Annex E)
		if (mode === 'client') assert.htmlEqual(target.innerHTML, '<input><button>reset</button><output>hello</output>');
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, 'hello');

		input.value = 'world';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'world');

		button.click();
		flushSync();
		assert.equal(input.value, 'reset');
		assert.equal(output.textContent, 'reset');
	}
});
