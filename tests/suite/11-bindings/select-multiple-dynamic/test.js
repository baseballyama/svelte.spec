import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.multiple', 'bind.server.select'],
	description: 'A multiple select follows mutations and reassignments of the bound array, including to an empty array, and a change assigns a new array in tree order',
	kind: 'runtime',
	ssrHtml: '<select multiple><option>a</option><option selected>b</option><option>c</option></select><button>push</button><button>empty</button><output>["b"]</output>',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [push, empty] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const sel = () => [...select.options].map((o) => o.selected);
		assert.deepEqual(sel(), [false, true, false]);
		push.click();
		flushSync();
		assert.deepEqual(sel(), [false, true, true]);
		empty.click();
		flushSync();
		assert.deepEqual(sel(), [false, false, false]);
		select.options[2].selected = true;
		select.options[0].selected = true;
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, '["a","c"]');
	}
});
