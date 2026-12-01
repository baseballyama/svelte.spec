import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.radio', 'bind.server.group'],
	description: 'A radio group is checked where the value equals the bound value, and a change writes the value of the changed radio',
	kind: 'runtime',
	ssrHtml: '<input type="radio" value="a" /><input type="radio" value="b" checked /><input type="radio" value="c" /><button>c</button><button>none</button><output>b</output>',

	test({ target, assert, flushSync }) {
		const inputs = target.querySelectorAll('input');
		const [c, none] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const checked = () => [...inputs].map((i) => i.checked);
		assert.deepEqual(checked(), [false, true, false]);

		inputs[0].click();
		flushSync();
		assert.equal(output.textContent, 'a');

		c.click();
		flushSync();
		assert.deepEqual(checked(), [false, false, true]);

		none.click();
		flushSync();
		assert.deepEqual(checked(), [false, false, false]);
	}
});
