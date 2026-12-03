import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.syntax.ts-erasure'],
	description: 'TypeScript wrappers (as, !, satisfies, angle-bracket assertions) around the binding expression or its parts are erased: the binding reads and assigns the unwrapped target',
	kind: 'runtime',
	ssrHtml: '<input value="x" /><input value="y" /><input value="z" /><input value="y" /><input value="x" /><output>x y z</output>',

	test({ target, assert, flushSync, mode }) {
		// when a hydrated control loses its server-rendered value/checked/text default is implementation-defined (Annex E)
		if (mode === 'client') assert.htmlEqual(target.innerHTML, '<input /><input /><input /><input /><input /><output>x y z</output>');
		const inputs = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual([...inputs].map((i) => i.value), ['x', 'y', 'z', 'y', 'x']);
		const type = (input, text) => {
			input.value = text;
			input.dispatchEvent(new window.Event('input', { bubbles: true }));
			flushSync();
		};
		type(inputs[0], 'X');
		type(inputs[1], 'Y');
		type(inputs[2], 'Z');
		assert.equal(output.textContent, 'X Y Z');
		type(inputs[3], 'W');
		assert.equal(output.textContent, 'X W Z');
		assert.equal(inputs[1].value, 'W');
		type(inputs[4], 'V');
		assert.equal(output.textContent, 'V W Z');
		assert.equal(inputs[0].value, 'V');
	}
});
