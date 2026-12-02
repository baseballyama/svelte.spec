import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.initial', 'bind.value.input-event', 'bind.runtime.member'],
	description: 'Bindings to members of each items read and assign the item of their own iteration, also after items are added and removed',
	kind: 'runtime',
	ssrHtml: '<input value="a" /><input value="b" /><button>add</button><button>shift</button><output>a,b</output>',

	test({ target, assert, flushSync }) {
		const [add, shift] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const inputs = () => [...target.querySelectorAll('input')];
		const type = (input, value) => {
			input.value = value;
			input.dispatchEvent(new window.Event('input', { bubbles: true }));
			flushSync();
		};

		type(inputs()[1], 'B');
		assert.equal(output.textContent, 'a,B');

		add.click();
		flushSync();
		assert.deepEqual(inputs().map((i) => i.value), ['a', 'B', 'c']);

		shift.click();
		flushSync();
		assert.deepEqual(inputs().map((i) => i.value), ['B', 'c']);

		type(inputs()[0], 'X');
		assert.equal(output.textContent, 'X,c');
	}
});
