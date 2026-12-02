import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.number', 'bind.target.input-type', 'bind.runtime.after-attributes'],
	description: 'Whether an input is number-like is decided by its type at the time of each conversion, including a dynamic type given by an attribute or a spread attribute (from the Svelte test bind-value-input-type-dynamic)',
	kind: 'runtime',
	ssrHtml: '<input value="x" type="text" /><input value="y" type="text" /><button>number</button><button>range</button><button>text</button><output>string:x string:y</output>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [number, range, text] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const type = (input, value) => {
			input.value = value;
			input.dispatchEvent(new window.Event('input', { bubbles: true }));
		};

		number.click();
		flushSync();
		type(a, '1');
		type(b, '2');
		flushSync();
		assert.equal(output.textContent, 'number:1 number:2');

		range.click();
		flushSync();
		type(a, '3');
		type(b, '4');
		flushSync();
		assert.equal(output.textContent, 'number:3 number:4');

		text.click();
		flushSync();
		type(a, 'p');
		type(b, '5');
		flushSync();
		assert.equal(output.textContent, 'string:p string:5');
	}
});
