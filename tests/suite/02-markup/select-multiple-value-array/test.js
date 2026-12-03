import { defineTest } from '#harness';

/** @param {HTMLSelectElement} s */
const selected = (s) => [...s.selectedOptions].map((o) => o.value);

export default defineTest({
	spec: ['html.select.multiple-value', 'html.select.value-update', 'html.select.server'],
	description: 'For a select with multiple, an array value selects exactly the options whose value it includes, initially, when the value changes (including to an empty array) and when the options change',
	kind: 'runtime',
	compileOptions: { runes: true },
	ssrHtml: '<button>v</button> <button>e</button> <button>bc</button> <button>o</button> <select multiple=""><option selected="">a</option><option>b</option></select>',
	test: async ({ target, assert, flushSync }) => {
		const [v, e, bc, o] = target.querySelectorAll('button');
		const select = /** @type {HTMLSelectElement} */ (target.querySelector('select'));
		assert.deepEqual(selected(select), ['a']);
		assert.ok(!select.hasAttribute('value'));
		v.click();
		flushSync();
		assert.deepEqual(selected(select), ['b']);
		e.click();
		flushSync();
		assert.deepEqual(selected(select), []);
		bc.click();
		flushSync();
		assert.deepEqual(selected(select), ['b']);
		o.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(selected(select), ['b', 'c']);
	}
});
