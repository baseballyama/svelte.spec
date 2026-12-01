import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.multiple', 'bind.select.multiple-nullish', 'bind.server.select'],
	description: 'A bound multiple select selects exactly the options whose values the bound array includes, keeps its selection for a nullish value, and writes an array of the selected values on change',
	kind: 'runtime',
	ssrHtml: '<select multiple><option>a</option><option selected>b</option><option selected>c</option></select><button>a</button><button>undefined</button><output>["b","c"]</output>',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [a, undef] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const sel = () => [...select.options].map((o) => o.selected);
		assert.deepEqual(sel(), [false, true, true]);

		a.click();
		flushSync();
		assert.deepEqual(sel(), [true, false, false]);

		undef.click();
		flushSync();
		assert.deepEqual(sel(), [true, false, false]);

		select.options[2].selected = true;
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, '["a","c"]');
	}
});
