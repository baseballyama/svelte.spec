import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.checkbox', 'bind.group.order', 'bind.server.group'],
	description: 'A checkbox group is checked where the bound array includes the value; a change writes the values of all checked members in document order',
	kind: 'runtime',
	ssrHtml: '<input type="checkbox" value="a" /><input type="checkbox" value="b" /><input type="checkbox" value="c" checked /><button>ab</button><button>null</button><output>["c"]</output>',

	test({ target, assert, flushSync }) {
		const inputs = target.querySelectorAll('input');
		const [ab, nul] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const checked = () => [...inputs].map((i) => i.checked);
		assert.deepEqual(checked(), [false, false, true]);

		inputs[0].click();
		flushSync();
		assert.equal(output.textContent, '["a","c"]');

		inputs[2].click();
		flushSync();
		assert.equal(output.textContent, '["a"]');

		ab.click();
		flushSync();
		assert.deepEqual(checked(), [true, true, false]);

		nul.click();
		flushSync();
		assert.deepEqual(checked(), [false, false, false]);
	}
});
